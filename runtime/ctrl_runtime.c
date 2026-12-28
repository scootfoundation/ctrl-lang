// The runtime for ctrl programs. Every ctrl value is one 64-bit word: an
// integer, the bits of a double, or a pointer.
//
// Memory is reference counted. Each object has a header before it: how many
// holders it has, its kind, and which of its words are themselves objects.
// The compiler knows the type of every value, so it calls ctrl_dup and
// ctrl_drop only on values that are objects (or 0, the empty list or map).
//
// The rule in compiled code: every name and every result is an owner. Passing
// a value on passes the reference; reading a name takes a new one. The
// functions here only borrow their arguments, and give back owned results.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef __wasm__
#include <pthread.h>
#include <sys/mman.h>
#include <ucontext.h>
#endif

typedef int64_t value;

// Set while a `final` operation is on its way back to its `try`.
value ctrl_unwinding;
value ctrl_value;

#define PTR(type, v) ((type *)(uintptr_t)(v))
#define VAL(p) ((value)(uintptr_t)(p))

_Noreturn void ctrl_stop(const char *message) {
    fflush(stdout);
    fprintf(stderr, "stopped: %s\n", message);
    exit(2);
}

_Noreturn void ctrl_overflow(void) { ctrl_stop("integer overflow"); }
_Noreturn void ctrl_divide_by_zero(void) { ctrl_stop("division by zero"); }

// ---- memory

enum { BLOCK, STRING, LIST, MAP };
// a fiber is a STRING-like object with a mark in its boxed bits
#define FIBER_MARK 1

// The compiler writes the same header before the constants it makes: a count of
// -1, and the object 16 bytes after the start.
typedef struct {
    int32_t count;     // holders; IMMORTAL for constants
    uint32_t words;    // size of the object in 8-byte words
    uint64_t info;     // the kind in the low two bits, and above them:
                       // BLOCK: which words are objects. LIST: 1 if items are.
                       // MAP: 1 if keys are, 2 if items are.
} header;

#define IMMORTAL (-1)
#define RELEASED (-2)
#define HEADER(v) (PTR(header, v) - 1)
#define SMALL 32   // sizes up to SMALL * 16 bytes are kept for reuse
#define KIND(h) ((h)->info & 3)
#define BOXED(h) ((h)->info >> 2)

static int64_t live;
static void *spare[SMALL + 1];

static void *allocate(size_t size, uint32_t kind, uint64_t boxed) {
    size_t slots = (sizeof(header) + size + 15) / 16;
    header *h = NULL;
#ifndef CTRL_SYSTEM_MALLOC
    if (slots <= SMALL) {
        if (spare[slots]) {
            h = spare[slots];
            spare[slots] = *(void **)h;
        } else {
            static char *next, *end;
            if (slots * 16 > (size_t)(end - next)) {
                next = malloc(1 << 22);
                if (!next) ctrl_stop("out of memory");
                end = next + (1 << 22);
            }
            h = (header *)next;
            next += slots * 16;
        }
    }
#endif
    if (!h) {
        h = malloc(sizeof(header) + size);
        if (!h) ctrl_stop("out of memory");
    }
    h->count = 1;
    h->words = (uint32_t)((size + 7) / 8);
    h->info = boxed << 2 | kind;
    live++;
    return h + 1;
}

static void release(header *h) {
    size_t slots = (sizeof(header) + (size_t)h->words * 8 + 15) / 16;
    live--;
#ifdef CTRL_CHECK_RELEASED
    h->count = RELEASED;
    memset(h + 1, 0xA5, (size_t)h->words * 8);
    return;
#endif
#ifndef CTRL_SYSTEM_MALLOC
    if (slots <= SMALL) {
        *(void **)h = spare[slots];
        spare[slots] = h;
        return;
    }
#endif
    (void)slots;
    free(h);
}

// Built with -DCTRL_CHECK_RELEASED, a released object is never used again, and
// touching its count stops the program. For testing the compiler.
static void check_alive(header *h) {
#ifdef CTRL_CHECK_RELEASED
    if (h->count == RELEASED) ctrl_stop("an object was used after it was released");
#endif
    (void)h;
}

void ctrl_dup(value v) {
    if (!v) return;
    check_alive(HEADER(v));
    if (HEADER(v)->count > 0) HEADER(v)->count++;
}

// Objects waiting to be released, so that a long chain needs no deep recursion.
static value *pending;
static size_t pending_length, pending_capacity;

static void lose(value v) {
    if (!v) return;
    header *h = HEADER(v);
    check_alive(h);
    if (h->count < 0 || --h->count > 0) return;
    if (pending_length == pending_capacity) {
        pending_capacity = pending_capacity ? pending_capacity * 2 : 1024;
        pending = realloc(pending, pending_capacity * sizeof(value));
        if (!pending) ctrl_stop("out of memory");
    }
    pending[pending_length++] = v;
}

typedef struct list {
    struct list *left, *right;
    value size, height, item;
} list;

typedef struct map {
    struct map *left, *right;
    value height, key, item;
} map;

static void abandon(value v);

void ctrl_drop(value v) {
    lose(v);
    while (pending_length) {
        value next = pending[--pending_length];
        header *h = HEADER(next);
        if (KIND(h) == BLOCK) {
            value *words = PTR(value, next);
            for (uint64_t mask = BOXED(h); mask; mask &= mask - 1) lose(words[__builtin_ctzll(mask)]);
        } else if (KIND(h) == LIST) {
            list *l = PTR(list, next);
            lose(VAL(l->left));
            lose(VAL(l->right));
            if (BOXED(h)) lose(l->item);
        } else if (KIND(h) == MAP) {
            map *m = PTR(map, next);
            lose(VAL(m->left));
            lose(VAL(m->right));
            if (BOXED(h) & 1) lose(m->key);
            if (BOXED(h) & 2) lose(m->item);
        } else if (KIND(h) == STRING && BOXED(h) == FIBER_MARK) {
            abandon(next);
        }
        release(h);
    }
}


// An object of `bytes` bytes whose words marked in `boxed` are objects.
value ctrl_object(value bytes, value boxed) { return VAL(allocate((size_t)bytes, BLOCK, (uint64_t)boxed)); }

// ---- paused code
//
// A `try` with a clause that keeps `resume` runs its block on a stack of its
// own. Performing such an operation switches from there back to whoever last
// started or resumed the block, and `resume` switches in again. The fibers that
// are running form a chain through `parent`, from the innermost outwards.

#ifndef __wasm__
#define STACK_SIZE ((size_t)1 << 23)
#define MAX_ARGUMENTS 16
#define CANCELLED 1   // what ctrl_unwinding holds while abandoned code unwinds

typedef struct fiber {
    ucontext_t context;        // where the paused code is
    ucontext_t back;           // where to go when it pauses or ends
    struct fiber *parent;      // the fiber that was running when it was entered
    struct fiber *leaf;        // the innermost fiber of the paused code
    char *stack;
    value id;
    value body;                // the block, until it starts
    value result;
    value suspensions;         // how often it has paused
    value operation;
    value arguments[MAX_ARGUMENTS];
    value input;               // what the pause gives back
    int started, done, waiting, running;
} fiber;

static fiber *current;         // the innermost running fiber; NULL is the main stack
static value fiber_count;
static value outgoing[MAX_ARGUMENTS];
static void *spare_stacks[64];
static int spare_stack_count;

__attribute__((weak)) void ctrl_fiber_start(value body, value self) {
    (void)body;
    (void)self;
}

static void enter(unsigned high, unsigned low) {
    fiber *f = (fiber *)(uintptr_t)(((uint64_t)high << 32) | low);
    f->started = 1;
    ctrl_fiber_start(f->body, VAL(f));
    ctrl_stop("a paused block came back twice");
}

value ctrl_fiber_new(void) {
    fiber *f = allocate(sizeof(fiber), STRING, FIBER_MARK);
    memset(f, 0, sizeof(fiber));
    f->id = ++fiber_count;
    return VAL(f);
}

value ctrl_fiber_id(value self) { return PTR(fiber, self)->id; }

// Takes over the block the fiber is to run.
value ctrl_fiber_load(value self, value body) {
    fiber *f = PTR(fiber, self);
    f->body = body;
    if (spare_stack_count) {
        f->stack = spare_stacks[--spare_stack_count];
    } else {
        f->stack = mmap(NULL, STACK_SIZE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (f->stack == MAP_FAILED) ctrl_stop("out of memory for a paused block");
        mprotect(f->stack, 4096, PROT_NONE);
    }
    getcontext(&f->context);
    f->context.uc_stack.ss_sp = f->stack;
    f->context.uc_stack.ss_size = STACK_SIZE;
    f->context.uc_link = NULL;
    uint64_t address = (uint64_t)(uintptr_t)f;
    makecontext(&f->context, (void (*)(void))enter, 2, (unsigned)(address >> 32), (unsigned)address);
    f->leaf = f;
    f->waiting = 1;
    return 0;
}

static void free_stack(fiber *f) {
    if (!f->stack) return;
    if (spare_stack_count < 64) {
        spare_stacks[spare_stack_count++] = f->stack;
    } else {
        munmap(f->stack, STACK_SIZE);
    }
    f->stack = NULL;
}

// Run the fiber until it pauses or ends.
static void go(fiber *f) {
    f->waiting = 0;
    f->running = 1;
    f->parent = current;
    current = f->leaf;
    swapcontext(&f->back, &f->leaf->context);
    current = f->parent;
    f->running = 0;
    if (f->done) free_stack(f);
}

// Start the block, or give the pause numbered `suspension` its answer. Gives 1
// if the block has ended and 0 if it paused.
value ctrl_fiber_switch(value self, value suspension, value input) {
    fiber *f = PTR(fiber, self);
    if (f->done || f->running || suspension != f->suspensions) ctrl_stop("resume was already called");
    f->input = input;
    go(f);
    return f->done;
}

value ctrl_fiber_result(value self) { return PTR(fiber, self)->result; }
value ctrl_fiber_operation(value self) { return PTR(fiber, self)->operation; }
value ctrl_fiber_take(value self, value index) { return PTR(fiber, self)->arguments[index]; }
value ctrl_fiber_suspensions(value self) { return PTR(fiber, self)->suspensions; }

value ctrl_fiber_arg(value index, value argument) {
    if (index >= MAX_ARGUMENTS) ctrl_stop("too many arguments for a paused operation");
    outgoing[index] = argument;
    return 0;
}

// Pause the block of the fiber `id`, which has the code running now inside it.
value ctrl_fiber_suspend(value id, value operation) {
    fiber *f = current;
    while (f && f->id != id) f = f->parent;
    if (!f) ctrl_stop("an operation was performed after its try had ended");
    memcpy(f->arguments, outgoing, sizeof outgoing);
    f->operation = operation;
    f->suspensions++;
    f->waiting = 1;
    f->leaf = current;
    swapcontext(&f->leaf->context, &f->back);
    return f->input;
}

void ctrl_fiber_finish(value self, value result) {
    fiber *f = PTR(fiber, self);
    f->result = result;
    f->done = 1;
    setcontext(&f->back);
}

// Nobody can resume the paused code any more: unwind it, releasing what it holds.
static void abandon(value self) {
    fiber *f = PTR(fiber, self);
    if (f->done) return;
    if (!f->started && f->suspensions == 0 && f->waiting && f->body) {
        ctrl_drop(f->body);
        free_stack(f);
        return;
    }
    value unwinding = ctrl_unwinding, carried = ctrl_value;
    while (!f->done) {
        ctrl_unwinding = CANCELLED;
        f->input = 0;
        go(f);
    }
    ctrl_unwinding = unwinding;
    ctrl_value = carried;
}

#else

// WebAssembly has no way to switch stacks from C, so nothing can be paused.
static value no_pausing(void) { ctrl_stop("pausing is not supported in WebAssembly yet"); }
value ctrl_fiber_new(void) { return no_pausing(); }
value ctrl_fiber_id(value f) { return no_pausing(); }
value ctrl_fiber_load(value f, value body) { return no_pausing(); }
value ctrl_fiber_switch(value f, value suspension, value input) { return no_pausing(); }
value ctrl_fiber_result(value f) { return no_pausing(); }
value ctrl_fiber_operation(value f) { return no_pausing(); }
value ctrl_fiber_take(value f, value index) { return no_pausing(); }
value ctrl_fiber_suspensions(value f) { return no_pausing(); }
value ctrl_fiber_arg(value index, value argument) { return no_pausing(); }
value ctrl_fiber_suspend(value id, value operation) { return no_pausing(); }
void ctrl_fiber_finish(value f, value result) { no_pausing(); }
static void abandon(value f) {}

#endif

// ---- strings

typedef struct { value length; char bytes[]; } string;

static string *string_of_length(value length) {
    string *s = allocate(sizeof(string) + (size_t)length + 1, STRING, 0);
    s->length = length;
    s->bytes[length] = 0;
    return s;
}

static value new_string(const char *bytes, value length) {
    string *s = string_of_length(length);
    if (length) memcpy(s->bytes, bytes, (size_t)length);
    return VAL(s);
}

value ctrl_string_length(value s) { return PTR(string, s)->length; }

value ctrl_string_byte_at(value s, value index) {
    if (index < 0 || index >= PTR(string, s)->length) ctrl_stop("byte index out of range");
    return (unsigned char)PTR(string, s)->bytes[index];
}

value ctrl_string_slice(value s, value from, value to) {
    if (from < 0 || to < from || to > PTR(string, s)->length) ctrl_stop("slice out of range");
    return new_string(PTR(string, s)->bytes + from, to - from);
}

value ctrl_string_concat(value a, value b) {
    string *x = PTR(string, a), *y = PTR(string, b);
    string *s = string_of_length(x->length + y->length);
    memcpy(s->bytes, x->bytes, (size_t)x->length);
    memcpy(s->bytes + x->length, y->bytes, (size_t)y->length);
    return VAL(s);
}

static int compare_strings(value a, value b) {
    string *x = PTR(string, a), *y = PTR(string, b);
    value shorter = x->length < y->length ? x->length : y->length;
    int order = memcmp(x->bytes, y->bytes, (size_t)shorter);
    if (order) return order;
    return (x->length > y->length) - (x->length < y->length);
}

value ctrl_string_equal(value a, value b) { return compare_strings(a, b) == 0; }

value ctrl_integer_to_string(value n) {
    char text[32];
    int length = snprintf(text, sizeof text, "%lld", (long long)n);
    return new_string(text, length);
}

static double as_double(value bits) {
    double d;
    memcpy(&d, &bits, sizeof d);
    return d;
}

value ctrl_number_literal(value text) {
    string *s = PTR(string, text);
    double number = strtod(s->bytes, NULL);
    value bits;
    memcpy(&bits, &number, sizeof bits);
    return bits;
}

value ctrl_number_to_string(value bits) {
    double d = as_double(bits);
    char text[64];
    int length;
    if (d == floor(d) && fabs(d) < 1e21) {
        length = snprintf(text, sizeof text, "%.0f", d == 0 ? 0.0 : d);
    } else {
        // The fewest digits that read back as the same number.
        for (int digits = 1;; digits++) {
            length = snprintf(text, sizeof text, "%.*g", digits, d);
            if (digits == 17 || strtod(text, NULL) == d) break;
        }
    }
    return new_string(text, length);
}

value ctrl_truncate(value bits) {
    double d = as_double(bits);
    if (!(d >= -9223372036854775808.0 && d < 9223372036854775808.0)) ctrl_overflow();
    return (value)d;
}

// ---- lists: balanced trees ordered by position, so an update copies one path
//
// Inside these functions a node or item passed in is owned by the callee, and
// `boxed` says whether items are objects.

static value size_of(list *l) { return l ? l->size : 0; }
static value height_of(list *l) { return l ? l->height : 0; }

static list *keep(list *l) {
    ctrl_dup(VAL(l));
    return l;
}

static value held(value item, int boxed) {
    if (boxed) ctrl_dup(item);
    return item;
}

static list *node(list *left, value item, list *right, int boxed) {
    list *n = allocate(sizeof(list), LIST, (uint64_t)boxed);
    n->left = left;
    n->right = right;
    n->item = item;
    n->size = size_of(left) + size_of(right) + 1;
    value a = height_of(left), b = height_of(right);
    n->height = (a > b ? a : b) + 1;
    return n;
}

// Take a node apart, giving up the reference to it.
static void open(list *n, list **left, value *item, list **right, int boxed) {
    *left = keep(n->left);
    *item = held(n->item, boxed);
    *right = keep(n->right);
    ctrl_drop(VAL(n));
}

// For two sides whose heights differ by at most two.
static list *balance(list *left, value item, list *right, int boxed) {
    value a = height_of(left), b = height_of(right);
    list *x, *y, *z, *w;
    value first, second;
    if (a > b + 1) {
        open(left, &x, &first, &y, boxed);
        if (height_of(x) >= height_of(y)) return node(x, first, node(y, item, right, boxed), boxed);
        open(y, &z, &second, &w, boxed);
        return node(node(x, first, z, boxed), second, node(w, item, right, boxed), boxed);
    }
    if (b > a + 1) {
        open(right, &x, &first, &y, boxed);
        if (height_of(y) >= height_of(x)) return node(node(left, item, x, boxed), first, y, boxed);
        open(x, &z, &second, &w, boxed);
        return node(node(left, item, z, boxed), second, node(w, first, y, boxed), boxed);
    }
    return node(left, item, right, boxed);
}

static list *join_lists(list *left, value item, list *right, int boxed) {
    list *x, *y;
    value other;
    if (height_of(left) > height_of(right) + 1) {
        open(left, &x, &other, &y, boxed);
        return balance(x, other, join_lists(y, item, right, boxed), boxed);
    }
    if (height_of(right) > height_of(left) + 1) {
        open(right, &x, &other, &y, boxed);
        return balance(join_lists(left, item, x, boxed), other, y, boxed);
    }
    return node(left, item, right, boxed);
}

static list *without_first(list *l, int boxed) {
    list *x, *y;
    value item;
    open(l, &x, &item, &y, boxed);
    if (!x) {
        if (boxed) ctrl_drop(item);
        return y;
    }
    return balance(without_first(x, boxed), item, y, boxed);
}

static int items_boxed(list *l) { return l ? (int)BOXED(HEADER(VAL(l))) : 0; }

value ctrl_list_length(value l) { return size_of(PTR(list, l)); }

static value borrowed_item(list *n, value index) {
    if (index < 0 || index >= size_of(n)) ctrl_stop("list index out of range");
    for (;;) {
        value before = size_of(n->left);
        if (index == before) return n->item;
        if (index < before) {
            n = n->left;
        } else {
            index -= before + 1;
            n = n->right;
        }
    }
}

value ctrl_list_get(value l, value index) {
    value item = borrowed_item(PTR(list, l), index);
    return held(item, items_boxed(PTR(list, l)));
}

static list *replaced(list *n, value index, value item, int boxed) {
    value before = size_of(n->left);
    list *left, *right;
    value here;
    open(n, &left, &here, &right, boxed);
    if (index < before) return node(replaced(left, index, item, boxed), here, right, boxed);
    if (index > before) return node(left, here, replaced(right, index - before - 1, item, boxed), boxed);
    if (boxed) ctrl_drop(here);
    return node(left, item, right, boxed);
}

value ctrl_list_update(value l, value index, value item, value boxed) {
    if (index < 0 || index >= size_of(PTR(list, l))) ctrl_stop("list index out of range");
    return VAL(replaced(keep(PTR(list, l)), index, held(item, (int)boxed), (int)boxed));
}

value ctrl_list_push(value l, value item, value boxed) {
    return VAL(join_lists(keep(PTR(list, l)), held(item, (int)boxed), NULL, (int)boxed));
}

value ctrl_list_concat(value a, value b) {
    if (!a || !b) {
        value other = a ? a : b;
        ctrl_dup(other);
        return other;
    }
    int boxed = items_boxed(PTR(list, b));
    value first = ctrl_list_get(b, 0);
    list *rest = without_first(keep(PTR(list, b)), boxed);
    return VAL(join_lists(keep(PTR(list, a)), first, rest, boxed));
}

value ctrl_list_tail(value l) {
    return VAL(without_first(keep(PTR(list, l)), items_boxed(PTR(list, l))));
}

// kind: 0 compares words, 1 numbers, 2 strings
static int equal(value a, value b, value kind) {
    if (kind == 1) return as_double(a) == as_double(b);
    if (kind == 2) return compare_strings(a, b) == 0;
    return a == b;
}

value ctrl_list_contains(value l, value wanted, value kind) {
    list *n = PTR(list, l);
    if (!n) return 0;
    return equal(n->item, wanted, kind) || ctrl_list_contains(VAL(n->left), wanted, kind) ||
           ctrl_list_contains(VAL(n->right), wanted, kind);
}

value ctrl_list_sum_integer(value l) {
    value total = 0, length = ctrl_list_length(l);
    for (value i = 0; i < length; i++)
        if (__builtin_add_overflow(total, borrowed_item(PTR(list, l), i), &total)) ctrl_overflow();
    return total;
}

value ctrl_list_sum_number(value l) {
    double total = 0;
    value length = ctrl_list_length(l), bits;
    for (value i = 0; i < length; i++) total += as_double(borrowed_item(PTR(list, l), i));
    memcpy(&bits, &total, sizeof bits);
    return bits;
}

value ctrl_string_join(value l, value separator) {
    value count = ctrl_list_length(l), total = 0;
    string *between = PTR(string, separator);
    for (value i = 0; i < count; i++)
        total += PTR(string, borrowed_item(PTR(list, l), i))->length + (i ? between->length : 0);
    string *result = string_of_length(total);
    char *at = result->bytes;
    for (value i = 0; i < count; i++) {
        string *part = PTR(string, borrowed_item(PTR(list, l), i));
        if (i) {
            memcpy(at, between->bytes, (size_t)between->length);
            at += between->length;
        }
        memcpy(at, part->bytes, (size_t)part->length);
        at += part->length;
    }
    return VAL(result);
}

// ---- maps: balanced trees ordered by key. kind: 0 integer keys, 2 string keys.
// `boxed` is 1 if keys are objects, plus 2 if items are.

static value depth_of(map *m) { return m ? m->height : 0; }

static map *keep_map(map *m) {
    ctrl_dup(VAL(m));
    return m;
}

static map *branch(map *left, value key, value item, map *right, int boxed) {
    map *m = allocate(sizeof(map), MAP, (uint64_t)boxed);
    m->left = left;
    m->right = right;
    m->key = key;
    m->item = item;
    value a = depth_of(left), b = depth_of(right);
    m->height = (a > b ? a : b) + 1;
    return m;
}

typedef struct { map *left, *right; value key, item; } parts;

static parts split(map *m, int boxed) {
    parts p = {keep_map(m->left), keep_map(m->right), held(m->key, boxed & 1), held(m->item, boxed & 2)};
    ctrl_drop(VAL(m));
    return p;
}

static map *rebalance(map *left, value key, value item, map *right, int boxed) {
    value a = depth_of(left), b = depth_of(right);
    if (a > b + 1) {
        parts l = split(left, boxed);
        if (depth_of(l.left) >= depth_of(l.right))
            return branch(l.left, l.key, l.item, branch(l.right, key, item, right, boxed), boxed);
        parts m = split(l.right, boxed);
        return branch(branch(l.left, l.key, l.item, m.left, boxed), m.key, m.item,
                      branch(m.right, key, item, right, boxed), boxed);
    }
    if (b > a + 1) {
        parts r = split(right, boxed);
        if (depth_of(r.right) >= depth_of(r.left))
            return branch(branch(left, key, item, r.left, boxed), r.key, r.item, r.right, boxed);
        parts m = split(r.left, boxed);
        return branch(branch(left, key, item, m.left, boxed), m.key, m.item,
                      branch(m.right, r.key, r.item, r.right, boxed), boxed);
    }
    return branch(left, key, item, right, boxed);
}

static int order(value a, value b, value kind) {
    if (kind == 2) return compare_strings(a, b);
    return (a > b) - (a < b);
}

static map *inserted(map *m, value key, value item, value kind, int boxed) {
    if (!m) return branch(NULL, key, item, NULL, boxed);
    int side = order(key, m->key, kind);
    parts p = split(m, boxed);
    if (side < 0) return rebalance(inserted(p.left, key, item, kind, boxed), p.key, p.item, p.right, boxed);
    if (side > 0) return rebalance(p.left, p.key, p.item, inserted(p.right, key, item, kind, boxed), boxed);
    if (boxed & 1) ctrl_drop(p.key);
    if (boxed & 2) ctrl_drop(p.item);
    return branch(p.left, key, item, p.right, boxed);
}

// The smallest entry of `m`, taken out of it.
static map *without_smallest(map *m, value *key, value *item, int boxed) {
    parts p = split(m, boxed);
    if (!p.left) {
        *key = p.key;
        *item = p.item;
        return p.right;
    }
    map *left = without_smallest(p.left, key, item, boxed);
    return rebalance(left, p.key, p.item, p.right, boxed);
}

static map *removed(map *m, value key, value kind, int boxed) {
    if (!m) return NULL;
    int side = order(key, m->key, kind);
    parts p = split(m, boxed);
    if (side < 0) return rebalance(removed(p.left, key, kind, boxed), p.key, p.item, p.right, boxed);
    if (side > 0) return rebalance(p.left, p.key, p.item, removed(p.right, key, kind, boxed), boxed);
    if (boxed & 1) ctrl_drop(p.key);
    if (boxed & 2) ctrl_drop(p.item);
    if (!p.left) return p.right;
    if (!p.right) return p.left;
    value next_key, next_item;
    map *right = without_smallest(p.right, &next_key, &next_item, boxed);
    return rebalance(p.left, next_key, next_item, right, boxed);
}

static int map_boxed(map *m) { return m ? (int)BOXED(HEADER(VAL(m))) : 0; }

// `None`, which is never released.
static struct { header head; value tag; } none = {{IMMORTAL, 1, 0}, 0};
#define NONE VAL(&none.tag)

static value some(value item, int boxed) {
    value *cell = PTR(value, ctrl_object(2 * sizeof(value), boxed ? 2 : 0));
    cell[0] = 1;
    cell[1] = held(item, boxed);
    return VAL(cell);
}

value ctrl_map_get(value m, value key, value kind) {
    map *n = PTR(map, m);
    int boxed = (map_boxed(n) & 2) != 0;
    while (n) {
        int side = order(key, n->key, kind);
        if (!side) return some(n->item, boxed);
        n = side < 0 ? n->left : n->right;
    }
    return NONE;
}

value ctrl_map_insert(value m, value key, value item, value kind, value boxed) {
    value k = held(key, (int)(boxed & 1)), v = held(item, (int)(boxed & 2));
    return VAL(inserted(keep_map(PTR(map, m)), k, v, kind, (int)boxed));
}

value ctrl_map_remove(value m, value key, value kind) {
    return VAL(removed(keep_map(PTR(map, m)), key, kind, map_boxed(PTR(map, m))));
}

static list *keys_into(map *m, list *result, int boxed) {
    if (!m) return result;
    result = keys_into(m->left, result, boxed);
    result = join_lists(result, held(m->key, boxed), NULL, boxed);
    return keys_into(m->right, result, boxed);
}

value ctrl_map_keys(value m) {
    return VAL(keys_into(PTR(map, m), NULL, map_boxed(PTR(map, m)) & 1));
}

// ---- the outside world

static int argument_count;
static char **argument_values;

static value some_owned(value item) {
    value result = some(item, 1);
    ctrl_drop(item);
    return result;
}

value ctrl_files_read(value path) {
    FILE *file = fopen(PTR(string, path)->bytes, "rb");
    if (!file) return NONE;
    size_t length = 0, capacity = 4096, got;
    char *bytes = malloc(capacity);
    while (bytes && (got = fread(bytes + length, 1, capacity - length, file)) > 0) {
        length += got;
        if (length == capacity) bytes = realloc(bytes, capacity *= 2);
    }
    if (!bytes) ctrl_stop("out of memory");
    int failed = ferror(file);
    fclose(file);
    value result = failed ? NONE : some_owned(new_string(bytes, (value)length));
    free(bytes);
    return result;
}

value ctrl_files_write(value path, value contents) {
    FILE *file = fopen(PTR(string, path)->bytes, "wb");
    if (!file) return 0;
    string *s = PTR(string, contents);
    int ok = fwrite(s->bytes, 1, (size_t)s->length, file) == (size_t)s->length;
    return (fclose(file) == 0) && ok;
}

value ctrl_process_arguments(void) {
    list *result = NULL;
    for (int i = 1; i < argument_count; i++) {
        value one = new_string(argument_values[i], (value)strlen(argument_values[i]));
        result = join_lists(result, one, NULL, 1);
    }
    return VAL(result);
}

value ctrl_process_print(value s) {
    fwrite(PTR(string, s)->bytes, 1, (size_t)PTR(string, s)->length, stdout);
    return 0;
}

value ctrl_process_exit(value status) {
    fflush(stdout);
    exit((int)status);
}

// Generated by the compiler: calls ctrl's main.
void ctrl_entry(void);

static void *run(void *unused) {
    (void)unused;
    ctrl_entry();
    if (ctrl_unwinding) ctrl_stop("a final operation had no handler left");
    return NULL;
}

int main(int argc, char **argv) {
    argument_count = argc;
    argument_values = argv;
#ifdef __wasm__
    run(NULL);   // the stack size is set when linking
#else
    // Walking a deep structure recurses deeply, so give the program a large stack.
    pthread_attr_t attributes;
    pthread_t thread;
    pthread_attr_init(&attributes);
    pthread_attr_setstacksize(&attributes, (size_t)1 << 29);
    if (pthread_create(&thread, &attributes, run, NULL)) ctrl_stop("cannot start the program");
    pthread_join(thread, NULL);
#endif
    // For testing: has everything the program made been released?
    if (live && getenv("CTRL_CHECK_MEMORY")) {
        fflush(stdout);
        fprintf(stderr, "leaked %lld objects\n", (long long)live);
    }
    return 0;
}
