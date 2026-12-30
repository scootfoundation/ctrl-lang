// The runtime for Trellis programs. Every Trellis value is one 64-bit word: an
// integer, the bits of a double, or a pointer.
//
// Memory is reference counted. Each object has a header before it: how many
// holders it has, its kind, and which of its words are themselves objects.
// The compiler knows the type of every value, so it calls trellis_dup and
// trellis_drop only on values that are objects (or 0, the empty list or map).
//
// The rule in compiled code: every name and every result is an owner. Passing
// a value on passes the reference; reading a name takes a new one. The
// functions here only borrow their arguments, and give back owned results.
#ifndef __wasm__
#define _GNU_SOURCE     // for the stack pointer of a fault, in ucontext
#endif
#include <math.h>
#include <stdint.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#ifndef __wasm__
#include <pthread.h>
#include <signal.h>
#include <unistd.h>
#include <sys/mman.h>
#include <ucontext.h>
#endif

typedef int64_t value;

// Set while a `final` operation is on its way back to its `try`.
_Thread_local value trellis_unwinding;
_Thread_local value trellis_value;

#define CANCELLED 1   // what trellis_unwinding holds while abandoned code unwinds

// The task whose code this thread is running. 0 is the program itself. Only a
// task that has a thread of its own has another number.
static _Thread_local value this_task;
static void park(const char *message);

#define PTR(type, v) ((type *)(uintptr_t)(v))
#define VAL(p) ((value)(uintptr_t)(p))

_Noreturn void trellis_stop(const char *message) {
    // a task with its own thread leaves stopping the program to whoever awaits it
    if (this_task) park(message);
    fflush(stdout);
    fprintf(stderr, "stopped: %s\n", message);
    exit(2);
}

_Noreturn void trellis_overflow(void) { trellis_stop("integer overflow"); }
_Noreturn void trellis_divide_by_zero(void) { trellis_stop("division by zero"); }

// ---- memory

enum { BLOCK, STRING, LIST, MAP };
// fibers and tasks are STRING-like objects with a mark in their boxed bits
#define FIBER_MARK 1
#define TASK_MARK 2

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
// An object that more than one thread can reach counts downwards from -3, with
// atomic operations: n holders are -2 - n. It is never changed in place, since
// every test for that asks for a count of 1.
#define IS_SHARED(count) ((count) < RELEASED)
// other threads may be counting a shared object while this one looks at it
#define COUNT(h) __atomic_load_n(&(h)->count, __ATOMIC_RELAXED)
#define HEADER(v) (PTR(header, v) - 1)
#define SMALL 32   // sizes up to SMALL * 16 bytes are kept for reuse
#define KIND(h) ((h)->info & 3)
#define BOXED(h) ((h)->info >> 2)

static _Thread_local int64_t live;   // made and not yet released, by this thread
static _Thread_local void *spare[SMALL + 1];

static void *allocate(size_t size, uint32_t kind, uint64_t boxed) {
    size = (size + 7) & ~(size_t)7;     // `words` counts whole words, so all of each is there
    size_t slots = (sizeof(header) + size + 15) / 16;
    header *h = NULL;
#ifndef TRELLIS_SYSTEM_MALLOC
    if (slots <= SMALL) {
        if (spare[slots]) {
            h = spare[slots];
            spare[slots] = *(void **)h;
        } else {
            static _Thread_local char *next, *end;
            if (slots * 16 > (size_t)(end - next)) {
                next = malloc(1 << 22);
                if (!next) trellis_stop("out of memory");
                end = next + (1 << 22);
            }
            h = (header *)next;
            next += slots * 16;
        }
    }
#endif
    if (!h) {
        h = malloc(sizeof(header) + size);
        if (!h) trellis_stop("out of memory");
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
#ifdef TRELLIS_CHECK_RELEASED
    h->count = RELEASED;
    memset(h + 1, 0xA5, (size_t)h->words * 8);
    return;
#endif
#ifndef TRELLIS_SYSTEM_MALLOC
    if (slots <= SMALL) {
        *(void **)h = spare[slots];
        spare[slots] = h;
        return;
    }
#endif
    (void)slots;
    free(h);
}

// Built with -DTRELLIS_CHECK_RELEASED, a released object is never used again, and
// touching its count stops the program. For testing the compiler.
static void check_alive(header *h) {
#ifdef TRELLIS_CHECK_RELEASED
    if (h->count == RELEASED) trellis_stop("an object was used after it was released");
#endif
    (void)h;
}

// Kept out of line, so that the usual case stays small enough to be inlined.
static __attribute__((noinline)) void dup_shared(header *h) {
    if (IS_SHARED(COUNT(h))) __atomic_fetch_sub(&h->count, 1, __ATOMIC_RELAXED);
}

void trellis_dup(value v) {
    if (!v) return;
    header *h = HEADER(v);
    check_alive(h);
    int32_t count = COUNT(h);
    if (__builtin_expect(count > 0, 1)) h->count = count + 1;
    else if (count != IMMORTAL) dup_shared(h);
}

// Objects waiting to be released, so that a long chain needs no deep recursion.
static _Thread_local value *pending;
static _Thread_local size_t pending_length, pending_capacity;

static void lose(value v) {
    if (!v) return;
    header *h = HEADER(v);
    check_alive(h);
    int32_t count = COUNT(h);
    if (count > 0) {
        if (--h->count > 0) return;
    } else {
        if (!IS_SHARED(count) || __atomic_fetch_add(&h->count, 1, __ATOMIC_ACQ_REL) != -3) return;
        h->count = 0;
    }
    if (pending_length == pending_capacity) {
        pending_capacity = pending_capacity ? pending_capacity * 2 : 1024;
        pending = realloc(pending, pending_capacity * sizeof(value));
        if (!pending) trellis_stop("out of memory");
    }
    pending[pending_length++] = v;
}

// A list is one leaf, with all its items side by side, or a balanced tree whose
// leaves hold up to CHUNK of them. A leaf has height 1 and its items in place of
// two children: `size` of them, after `start` places that taking the head off
// has left empty. A list stays one leaf for as long as it is only read, added to
// at the end, or changed by its only holder. The first change to one that
// something else holds turns it into a tree where it is (`split_up`), so that no
// later change has to copy it all. A leaf of more than CHUNK items is never part
// of a tree.
//
// A leaf that is split because it is to be shared between threads leaves
// behind it `whole`, a leaf of the same items side by side, so that reading one
// by position does not come to walk the tree. It owns nothing: the items are the
// tree's, and a shared list is never changed, so they stay as they are.
typedef struct list {
    value size, height;
    union {
        struct { struct list *left, *right, *whole; };
        struct { value start; value places[0]; };
    };
} list;
#define CHUNK 32
#define FLAT ((value)1 << 28)   // the most a list holds as one leaf

typedef struct map {
    struct map *left, *right;
    value height, key, item;
} map;

// A map is a balanced tree ordered by key. One built up from empty by its only
// holder starts as a hash table instead, which its root node points to, and
// stays one while it is only read and added to by that holder. Anything else
// (listing its keys, removing one, adding to one that is kept, or letting
// another thread reach it) turns it into the tree where it is (`settle_map`), for
// good. So does a key that has to be put far from where its hash points, so that
// keys chosen to collide cost what a tree costs and no more. A table has a height of -1, its slots in place of `left`, how many are
// used in place of `right`, how many there are in `key`, and the kind of its
// keys in `item`.
typedef struct { uint64_t hash; value key, item; } slot;   // a hash of 0 is empty
#define TABLE(m) ((m)->height < 0)
#define SLOTS(m) ((slot *)(m)->left)
#define USED(m) ((value)(m)->right)

static void abandon(value v);
static void release_task(value v);

static __attribute__((noinline)) void drop_last(value v) {
    header *first = HEADER(v);
    // a record of plain words holds nothing else to let go of
    if (first->info == BLOCK && first->count == 1) {
        release(first);
        return;
    }
    lose(v);
    while (pending_length) {
        value next = pending[--pending_length];
        header *h = HEADER(next);
        if (KIND(h) == BLOCK) {
            value *words = PTR(value, next);
            for (uint64_t mask = BOXED(h); mask; mask &= mask - 1) lose(words[__builtin_ctzll(mask)]);
        } else if (KIND(h) == LIST) {
            list *l = PTR(list, next);
            if (l->height > 1) {
                lose(VAL(l->left));
                lose(VAL(l->right));
                if (l->whole) release(HEADER(VAL(l->whole)));
            } else if (BOXED(h) == 1) {
                for (value i = 0; i < l->size; i++) lose(l->places[l->start + i]);
            }
        } else if (KIND(h) == MAP) {
            map *m = PTR(map, next);
            if (TABLE(m)) {
                for (value i = 0; i < m->key; i++) {
                    if (!SLOTS(m)[i].hash) continue;
                    if (BOXED(h) & 1) lose(SLOTS(m)[i].key);
                    if (BOXED(h) & 2) lose(SLOTS(m)[i].item);
                }
                free(SLOTS(m));
                release(h);
                continue;
            }
            lose(VAL(m->left));
            lose(VAL(m->right));
            if (BOXED(h) & 1) lose(m->key);
            if (BOXED(h) & 2) lose(m->item);
        } else if (KIND(h) == STRING && BOXED(h) == FIBER_MARK) {
            abandon(next);
        } else if (KIND(h) == STRING && BOXED(h) == TASK_MARK) {
            release_task(next);
        }
        release(h);
    }
}


static __attribute__((noinline)) void drop_shared(value v) {
    header *h = HEADER(v);
    if (IS_SHARED(COUNT(h)) && __atomic_fetch_add(&h->count, 1, __ATOMIC_ACQ_REL) == -3) {
        h->count = 1;
        drop_last(v);
    }
}

// Small enough to be inlined: most calls only take one from a count.
void trellis_drop(value v) {
    if (!v) return;
    header *h = HEADER(v);
    check_alive(h);
    int32_t count = COUNT(h);
    if (__builtin_expect(count > 1, 1)) h->count = count - 1;
    else if (count == 1) drop_last(v);
    else if (count != IMMORTAL) drop_shared(v);
}

// An object of `bytes` bytes whose words marked in `boxed` are objects.
value trellis_object(value bytes, value boxed) { return VAL(allocate((size_t)bytes, BLOCK, (uint64_t)boxed)); }

// ---- reuse

// The arm of a `match` is done with its subject. If nothing else holds it, what
// its fields held is let go and the memory is given back for another value.
value trellis_reuse(value v) {
    header *h = HEADER(v);
    check_alive(h);
    if (COUNT(h) != 1) {
        trellis_drop(v);
        return 0;
    }
    value *words = PTR(value, v);
    for (uint64_t mask = BOXED(h); mask; mask &= mask - 1) trellis_drop(words[__builtin_ctzll(mask)]);
    h->info = BLOCK;
    return v;
}

value trellis_object_reusing(value spare, value bytes, value boxed) {
    if (!spare) return trellis_object(bytes, boxed);
    HEADER(spare)->info = (uint64_t)boxed << 2 | BLOCK;
    return spare;
}

// A record about to have the fields marked in `given` replaced: itself if
// nothing else holds it, and otherwise a copy, which the caller's reference goes
// to. Either way the old values of those fields are no longer its own, and the
// caller stores the new ones.
value trellis_unshared(value v, value given) {
    header *h = HEADER(v);
    check_alive(h);
    value *from = PTR(value, v);
    uint64_t boxed = BOXED(h);
    if (COUNT(h) == 1) {
        for (uint64_t mask = boxed & (uint64_t)given; mask; mask &= mask - 1) trellis_drop(from[__builtin_ctzll(mask)]);
        return v;
    }
    value copy = trellis_object((value)h->words * 8, (value)boxed);
    memcpy(PTR(value, copy), from, (size_t)h->words * 8);
    for (uint64_t mask = boxed & ~(uint64_t)given; mask; mask &= mask - 1) trellis_dup(from[__builtin_ctzll(mask)]);
    trellis_drop(v);
    return copy;
}

// ---- paused code
//
// A `try` with a clause that keeps `resume` runs its block on a stack of its
// own. Performing such an operation switches from there back to whoever last
// started or resumed the block, and `resume` switches in again. The fibers that
// are running form a chain through `parent`, from the innermost outwards.

#ifndef __wasm__
#define STACK_SIZE ((size_t)1 << 23)
#define MAX_ARGUMENTS 16

// Switching stacks. `ucontext` also saves and restores the signal mask, which
// takes a call to the kernel each time, so on x86-64 only the registers a call
// preserves are saved. With shadow stacks that is not enough.
#if defined(__x86_64__) && !(defined(__CET__) && (__CET__ & 2))
#define OWN_SWITCH 1
typedef void *context;         // the stack pointer of the code that is not running

void trellis_switch(context *from, context *to);
void trellis_trampoline(void);

__asm__(
    ".text\n"
    ".p2align 4\n"
    ".globl trellis_switch\n"
    "trellis_switch:\n"
    "  pushq %rbp\n  pushq %rbx\n  pushq %r12\n  pushq %r13\n  pushq %r14\n  pushq %r15\n"
    "  subq $8, %rsp\n  stmxcsr (%rsp)\n  fnstcw 4(%rsp)\n"
    "  movq %rsp, (%rdi)\n"
    "  movq (%rsi), %rsp\n"
    "  ldmxcsr (%rsp)\n  fldcw 4(%rsp)\n  addq $8, %rsp\n"
    "  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbx\n  popq %rbp\n"
    "  ret\n"
    // where a new stack starts: the fiber is in r12
    ".globl trellis_trampoline\n"
    "trellis_trampoline:\n"
    "  movq %r12, %rdi\n"
    "  call trellis_enter\n"
    "  ud2\n"
);
#else
typedef ucontext_t context;

static void trellis_switch(context *from, context *to) { swapcontext(from, to); }
#endif

typedef struct fiber {
    context context_;          // where the paused code is
    context back;              // where to go when it pauses or ends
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
    value bindings;            // made by the code on this stack, innermost first
} fiber;

static _Thread_local fiber *current;   // the innermost running fiber; NULL is the thread's stack
static _Thread_local value fiber_count;
static _Thread_local value outgoing[MAX_ARGUMENTS];
static _Thread_local void *spare_stacks[64];
static _Thread_local int spare_stack_count;

__attribute__((weak)) void trellis_fiber_start(value body, value self) {
    (void)body;
    (void)self;
}

__attribute__((used)) void trellis_enter(fiber *f) {
    f->started = 1;
    trellis_fiber_start(f->body, VAL(f));
    trellis_stop("a paused block came back twice");
}

#ifdef OWN_SWITCH
// lay the new stack out as `trellis_switch` leaves one, returning to the trampoline
static void prepare(fiber *f) {
    uint64_t *top = (uint64_t *)(f->stack + STACK_SIZE);
    uint64_t *sp = top - 10;
    memset(sp, 0, 10 * sizeof *sp);
    __asm__ volatile("stmxcsr (%0)\n fnstcw 4(%0)" : : "r"(sp) : "memory");
    sp[4] = (uint64_t)(uintptr_t)f;                    // r12
    sp[7] = (uint64_t)(uintptr_t)trellis_trampoline;
    f->context_ = sp;
}
#else
static void enter(unsigned high, unsigned low) {
    trellis_enter((fiber *)(uintptr_t)(((uint64_t)high << 32) | low));
}

static void prepare(fiber *f) {
    getcontext(&f->context_);
    f->context_.uc_stack.ss_sp = f->stack;
    f->context_.uc_stack.ss_size = STACK_SIZE;
    f->context_.uc_link = NULL;
    uint64_t address = (uint64_t)(uintptr_t)f;
    makecontext(&f->context_, (void (*)(void))enter, 2, (unsigned)(address >> 32), (unsigned)address);
}
#endif

value trellis_fiber_new(void) {
    fiber *f = allocate(sizeof(fiber), STRING, FIBER_MARK);
    memset(f, 0, sizeof(fiber));
    f->id = ++fiber_count;
    return VAL(f);
}

value trellis_fiber_id(value self) { return PTR(fiber, self)->id; }

// Takes over the block the fiber is to run.
value trellis_fiber_load(value self, value body) {
    fiber *f = PTR(fiber, self);
    f->body = body;
    if (spare_stack_count) {
        f->stack = spare_stacks[--spare_stack_count];
    } else {
        f->stack = mmap(NULL, STACK_SIZE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (f->stack == MAP_FAILED) trellis_stop("out of memory for a paused block");
        mprotect(f->stack, 4096, PROT_NONE);
    }
    prepare(f);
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
    trellis_switch(&f->back, &f->leaf->context_);
    current = f->parent;
    f->running = 0;
    if (f->done) free_stack(f);
}

// Start the block, or give the pause numbered `suspension` its answer. Gives 1
// if the block has ended and 0 if it paused.
value trellis_fiber_switch(value self, value suspension, value input) {
    fiber *f = PTR(fiber, self);
    if (f->done || f->running || suspension != f->suspensions) trellis_stop("resume was already called");
    f->input = input;
    go(f);
    return f->done;
}

value trellis_fiber_result(value self) { return PTR(fiber, self)->result; }
value trellis_fiber_operation(value self) { return PTR(fiber, self)->operation; }
value trellis_fiber_take(value self, value index) { return PTR(fiber, self)->arguments[index]; }
value trellis_fiber_suspensions(value self) { return PTR(fiber, self)->suspensions; }

value trellis_fiber_arg(value index, value argument) {
    if (index >= MAX_ARGUMENTS) trellis_stop("too many arguments for a paused operation");
    outgoing[index] = argument;
    return 0;
}

// Pause the block of the fiber `id`, which has the code running now inside it.
value trellis_fiber_suspend(value id, value operation) {
    fiber *f = current;
    while (f && f->id != id) f = f->parent;
    if (!f) trellis_stop("an operation was performed after its try had ended");
    memcpy(f->arguments, outgoing, sizeof outgoing);
    f->operation = operation;
    f->suspensions++;
    f->waiting = 1;
    f->leaf = current;
    trellis_switch(&f->leaf->context_, &f->back);
    return f->input;
}

void trellis_fiber_finish(value self, value result) {
    fiber *f = PTR(fiber, self);
    f->result = result;
    f->done = 1;
    trellis_drop(f->bindings);   // left by tail calls of `resume`
    f->bindings = 0;
    context finished;          // never switched to again
    trellis_switch(&finished, &f->back);
}

// Nobody can resume the paused code any more: unwind it, releasing what it holds.
static void abandon(value self) {
    fiber *f = PTR(fiber, self);
    if (f->done) return;
    if (!f->started && f->suspensions == 0 && f->waiting && f->body) {
        trellis_drop(f->body);
        free_stack(f);
        return;
    }
    value unwinding = trellis_unwinding, carried = trellis_value;
    while (!f->done) {
        trellis_unwinding = CANCELLED;
        f->input = 0;
        go(f);
    }
    trellis_unwinding = unwinding;
    trellis_value = carried;
}

#else

// WebAssembly has no way to switch stacks from C, so nothing can be paused.
static value no_pausing(void) { trellis_stop("pausing is not supported in WebAssembly yet"); }
value trellis_fiber_new(void) { return no_pausing(); }
value trellis_fiber_id(value f) { return no_pausing(); }
value trellis_fiber_load(value f, value body) { return no_pausing(); }
value trellis_fiber_switch(value f, value suspension, value input) { return no_pausing(); }
value trellis_fiber_result(value f) { return no_pausing(); }
value trellis_fiber_operation(value f) { return no_pausing(); }
value trellis_fiber_take(value f, value index) { return no_pausing(); }
value trellis_fiber_suspensions(value f) { return no_pausing(); }
value trellis_fiber_arg(value index, value argument) { return no_pausing(); }
value trellis_fiber_suspend(value id, value operation) { return no_pausing(); }
void trellis_fiber_finish(value f, value result) { no_pausing(); }
static void abandon(value f) {}

#endif

// ---- stand-ins
//
// A handler is a block of the token of its `try` and a function for each
// operation. A stand-in is a block of STAND_IN, which no token is, and the
// handler it stands for when nothing else is said. The code paused by a `try`
// that keeps `resume` is given stand-ins, and each call of `resume` binds them to
// the caller's handlers.
//
// A binding is a block of the next one out, a stand-in, a handler and a short
// list of bindings the handler is to be looked up in before further out. Each stack
// has its own list, so that a call which is paused from around takes its
// bindings with it, and finds them again when it goes on. A list is never
// changed: a call that is not a tail call holds on to the list as it was, and
// puts it back when the call returns. A call of `resume` puts nothing back, and
// so can itself be a tail call. A binding of no stand-in holds the list a task
// started with, and nothing further out is seen.
#define STAND_IN 1
#define NEXT(b) (PTR(value, b)[0])
#define STOOD_FOR(b) (PTR(value, b)[1])
#define BOUND(b) (PTR(value, b)[2])
#define ALONG(b) (PTR(value, b)[3])
#define STANDS_IN(h) (PTR(value, h)[0] == STAND_IN)

static void share(value v);

static _Thread_local value root_bindings;   // those of the thread's own stack

#ifndef __wasm__
static fiber *innermost(void) { return current; }
static fiber *around(fiber *f) { return f->parent; }
static value *bindings_of(fiber *f) { return f ? &f->bindings : &root_bindings; }
#else
typedef void fiber;
static fiber *innermost(void) { return NULL; }
static fiber *around(fiber *f) { return f; }
static value *bindings_of(fiber *f) { (void)f; return &root_bindings; }
#endif

// where a search of the bindings has got to; `flat` once it is in a task's list,
// which is all there is to see
typedef struct { fiber *stack; value at; int flat; } cursor;

static cursor nearest(void) {
    cursor c = { innermost(), *bindings_of(innermost()), 0 };
    return c;
}

// the binding at the cursor, moving out to the next list where one has ended
static value binding_at(cursor *c) {
    for (;;) {
        if (!c->at) {
            if (c->flat || !c->stack) return 0;
            c->stack = around(c->stack);
            c->at = *bindings_of(c->stack);
        } else if (!STOOD_FOR(c->at)) {
            c->flat = 1;
            c->at = BOUND(c->at);
        } else {
            return c->at;
        }
    }
}

// The binding of `standin` from the cursor out, with the cursor left at it.
static value find(cursor *c, value standin) {
    value binding;
    while ((binding = binding_at(c)) && STOOD_FOR(binding) != standin) c->at = NEXT(binding);
    return binding;
}

// the binding of `standin` on this stack, or 0
static value here(value standin) {
    cursor c = nearest();
    value binding = find(&c, standin);
    return c.stack == innermost() ? binding : 0;
}

value trellis_standin(value handler) {
    value made = trellis_object(16, 2);
    PTR(value, made)[0] = STAND_IN;
    PTR(value, made)[1] = handler;
    return made;
}

// The handler a stand-in stands for. What a binding gives was looked up where it
// was made, so it goes on from further out than that.
static __attribute__((noinline)) value stood_for(value handler) {
    cursor from = nearest();
    do {
        cursor look = from;
        value binding = find(&look, handler);
        if (binding) {
            handler = BOUND(binding);
            look.at = ALONG(binding);
            from = look;
        } else {
            handler = PTR(value, handler)[1];
        }
    } while (STANDS_IN(handler));
    return handler;
}

// The handler that operations performed on this one go to. Kept small, so that it
// is inlined where they are performed.
value trellis_handler(value handler) {
    if (__builtin_expect(!STANDS_IN(handler), 1)) return handler;
    return stood_for(handler);
}

static value new_binding(value next, value standin, value handler, value along) {
    value made = trellis_object(32, 15);
    NEXT(made) = next;
    STOOD_FOR(made) = standin;
    BOUND(made) = handler;
    ALONG(made) = along;
    return made;
}

static value copied(value binding, value next) {
    trellis_dup(STOOD_FOR(binding));
    trellis_dup(BOUND(binding));
    trellis_dup(ALONG(binding));
    return new_binding(next, STOOD_FOR(binding), BOUND(binding), ALONG(binding));
}

// The bindings on this stack of the stand-ins that `handler` was made from, which
// may be replaced here while what goes through `handler` still means them.
static value made_from(value handler) {
    value list = 0, *end = &list;
    for (value at = handler; STANDS_IN(at);) {
        at = PTR(value, at)[1];
        if (!STANDS_IN(at)) break;
        value binding = here(at);
        if (!binding) continue;
        *end = copied(binding, 0);
        end = &NEXT(*end);
    }
    return list;
}

// `list` without its binding of `standin`, if it has one before a task's list.
static value without_binding(value list, value standin) {
    value at = list;
    while (at && STOOD_FOR(at) && STOOD_FOR(at) != standin) at = NEXT(at);
    if (!at || !STOOD_FOR(at)) {
        trellis_dup(list);
        return list;
    }
    value rest = NEXT(at);
    trellis_dup(rest);
    value made = 0, *end = &made;
    for (value b = list; b != at; b = NEXT(b)) {
        *end = copied(b, 0);
        end = &NEXT(*end);
    }
    *end = rest;
    return made;
}

// Binds a stand-in to `handler`, which it takes, in place of what it was bound to
// on this stack. With no stand-in, starts from the list `handler`.
value trellis_bind(value standin, value handler) {
    value *head = bindings_of(innermost());
    if (!standin) {
        *head = new_binding(*head, 0, handler, 0);
        return 0;
    }
    // what the handler means here, without going through a binding on this stack,
    // any of which a later call may replace
    value given = handler, along = 0;
    value bound = STANDS_IN(handler) ? here(handler) : 0;
    if (bound) {
        given = BOUND(bound);
        along = ALONG(bound);
        trellis_dup(given);
        trellis_dup(along);
        trellis_drop(handler);
    } else if (STANDS_IN(handler)) {
        along = made_from(handler);
    }
    value rest = without_binding(*head, standin);
    trellis_drop(*head);
    if (given == standin && !along) {   // says nothing
        trellis_drop(given);
        *head = rest;
    } else {
        trellis_dup(standin);
        *head = new_binding(rest, standin, given, along);
    }
    return 0;
}

// the list of this stack, held on to across a call
value trellis_bindings(void) {
    value list = *bindings_of(innermost());
    trellis_dup(list);
    return list;
}

// puts back what `trellis_bindings` gave before the call that has now returned
value trellis_restore(value list) {
    value *head = bindings_of(innermost());
    if (__builtin_expect(*head == list, 1)) {
        trellis_drop(list);
    } else {
        trellis_drop(*head);
        *head = list;
    }
    return 0;
}

// The bindings a task starting with `body` is to see: what each stand-in it can
// reach stands for here. It runs on another thread or later on this one, and sees
// the same either way.
value trellis_task_bindings(value body) {
    static _Thread_local value *found;
    static _Thread_local size_t capacity;
    size_t length = 0;
    cursor c = nearest();
    for (value binding; (binding = binding_at(&c)); c.at = NEXT(binding)) {
        size_t i = 0;
        while (i < length && found[i] != STOOD_FOR(binding)) i++;
        if (i < length) continue;
        if (length == capacity) {
            capacity = capacity ? capacity * 2 : 16;
            found = realloc(found, capacity * sizeof(value));
            if (!found) trellis_stop("out of memory");
        }
        found[length++] = STOOD_FOR(binding);
    }
    if (!length) return 0;
    share(body);
    value list = 0;
    for (int more = 1; more;) {
        more = 0;
        for (size_t i = 0; i < length; i++) {
            value standin = found[i];
            if (!standin || !IS_SHARED(COUNT(HEADER(standin)))) continue;
            value given = stood_for(standin);
            share(given);   // which may make more of them reachable
            trellis_dup(standin);
            trellis_dup(given);
            list = new_binding(list, standin, given, 0);
            found[i] = 0;
            more = 1;
        }
    }
    return list;
}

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

value trellis_string_length(value s) { return PTR(string, s)->length; }

value trellis_string_byte_at(value s, value index) {
    if (index < 0 || index >= PTR(string, s)->length) trellis_stop("byte index out of range");
    return (unsigned char)PTR(string, s)->bytes[index];
}

value trellis_string_slice(value s, value from, value to) {
    if (from < 0 || to < from || to > PTR(string, s)->length) trellis_stop("slice out of range");
    return new_string(PTR(string, s)->bytes + from, to - from);
}

value trellis_string_concat(value a, value b) {
    string *x = PTR(string, a), *y = PTR(string, b);
    string *s = string_of_length(x->length + y->length);
    memcpy(s->bytes, x->bytes, (size_t)x->length);
    memcpy(s->bytes + x->length, y->bytes, (size_t)y->length);
    return VAL(s);
}

// `a + b` where the caller hands `a` over. If nothing else holds it and there is
// room after it, `b` is written there. A string that has to move is given twice
// the room, so that building one piece by piece does not copy it every time.
value trellis_string_append(value a, value b) {
    string *x = PTR(string, a), *y = PTR(string, b);
    value length = x->length + y->length;
    if (COUNT(HEADER(a)) != 1) {
        value joined = trellis_string_concat(a, b);
        trellis_drop(a);
        return joined;
    }
    if (sizeof(string) + (size_t)length + 1 <= (size_t)HEADER(a)->words * 8) {
        memcpy(x->bytes + x->length, y->bytes, (size_t)y->length);
    } else {
        string *roomy = string_of_length(length * 2);
        memcpy(roomy->bytes, x->bytes, (size_t)x->length);
        memcpy(roomy->bytes + x->length, y->bytes, (size_t)y->length);
        trellis_drop(a);
        x = roomy;
    }
    x->length = length;
    x->bytes[length] = 0;
    return VAL(x);
}

static int compare_strings(value a, value b) {
    string *x = PTR(string, a), *y = PTR(string, b);
    value shorter = x->length < y->length ? x->length : y->length;
    int order = memcmp(x->bytes, y->bytes, (size_t)shorter);
    if (order) return order;
    return (x->length > y->length) - (x->length < y->length);
}

value trellis_string_equal(value a, value b) { return compare_strings(a, b) == 0; }

value trellis_integer_to_string(value n) {
    char text[32];
    int length = snprintf(text, sizeof text, "%lld", (long long)n);
    return new_string(text, length);
}

static double as_double(value bits) {
    double d;
    memcpy(&d, &bits, sizeof d);
    return d;
}

value trellis_number_literal(value text) {
    string *s = PTR(string, text);
    double number = strtod(s->bytes, NULL);
    value bits;
    memcpy(&bits, &number, sizeof bits);
    return bits;
}

value trellis_number_to_string(value bits) {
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

// The fewest digits that read back as the same `single`.
value trellis_single_to_string(value bits) {
    double d = as_double(bits);
    if (d == floor(d) || !isfinite(d)) return trellis_number_to_string(bits);
    char text[64];
    int length;
    for (int digits = 1;; digits++) {
        length = snprintf(text, sizeof text, "%.*g", digits, d);
        if (digits == 9 || (float)strtod(text, NULL) == (float)d) break;
    }
    return new_string(text, length);
}

value trellis_truncate(value bits) {
    double d = as_double(bits);
    if (!(d >= -9223372036854775808.0 && d < 9223372036854775808.0)) trellis_overflow();
    return (value)d;
}

// ---- lists: an update copies one leaf and the path to it
//
// Inside these functions a node passed in is owned by the callee, and `boxed`
// says whether items are objects: 1 if they are and 0 if not. It may instead be
// twice a number of words, for records of that many words, none an object, which
// are kept side by side in the leaves. A flat list stays flat, whatever a caller
// says, and reading a record from one gives a copy.

static value size_of(list *l) { return l ? l->size : 0; }
static value height_of(list *l) { return l ? l->height : 0; }

static list *keep(list *l) {
    trellis_dup(VAL(l));
    return l;
}

static int items_boxed(list *l) { return l ? (int)BOXED(HEADER(VAL(l))) : 0; }
static value width(int boxed) { return boxed > 1 ? boxed >> 1 : 1; }
static value *items_of(list *leaf) {
    int boxed = items_boxed(leaf);
    if (__builtin_expect(boxed <= 1, 1)) return leaf->places + leaf->start;
    return leaf->places + leaf->start * width(boxed);
}

// what to go by for a list: its own form if it is flat, else what the caller says
static int form_of(list *l, value boxed) {
    int form = items_boxed(l);
    return form > 1 ? form : (int)boxed;
}

static value held(value item, int boxed) {
    if (boxed) trellis_dup(item);
    return item;
}

// the same for an item of a list: a flat one is copied in, so nothing is held
static value held_item(value item, int boxed) { return held(item, boxed == 1); }

static list *new_leaf(value size, int boxed) {
    list *n = allocate(3 * sizeof(value) + (size_t)(size * width(boxed)) * sizeof(value), LIST, (uint64_t)boxed);
    n->size = size;
    n->height = 1;
    n->start = 0;
    return n;
}

static void copy_items(value *to, const value *from, value count, int boxed) {
    if (boxed != 1) {
        memcpy(to, from, (size_t)(count * width(boxed)) * sizeof(value));
        return;
    }
    for (value i = 0; i < count; i++) to[i] = held_item(from[i], boxed);
}

// puts an item, already held, in a place
static void put_item(value *place, value item, int boxed) {
    if (boxed > 1) memcpy(place, PTR(value, item), (size_t)width(boxed) * sizeof(value));
    else *place = item;
}

// the item in a place, as a value of its own if `keep` says so
static value record_at(const value *place, int boxed) {
    value copy = trellis_object(width(boxed) * 8, 0);
    memcpy(PTR(value, copy), place, (size_t)width(boxed) * sizeof(value));
    return copy;
}

static list *node(list *left, list *right, int boxed) {
    list *n = allocate(sizeof(list), LIST, (uint64_t)boxed);
    n->left = left;
    n->right = right;
    n->whole = NULL;
    n->size = left->size + right->size;
    value a = left->height, b = right->height;
    n->height = (a > b ? a : b) + 1;
    return n;
}

// Take an inner node apart, giving up the reference to it.
static void open(list *n, list **left, list **right) {
    *left = keep(n->left);
    *right = keep(n->right);
    trellis_drop(VAL(n));
}

// For two sides whose heights differ by at most two.
static list *balance(list *left, list *right, int boxed) {
    list *x, *y, *z, *w;
    if (left->height > right->height + 1) {
        open(left, &x, &y);
        if (x->height >= y->height) return node(x, node(y, right, boxed), boxed);
        open(y, &z, &w);
        return node(node(x, z, boxed), node(w, right, boxed), boxed);
    }
    if (right->height > left->height + 1) {
        open(right, &x, &y);
        if (y->height >= x->height) return node(node(left, x, boxed), y, boxed);
        open(x, &z, &w);
        return node(node(left, z, boxed), node(w, y, boxed), boxed);
    }
    return node(left, right, boxed);
}

static list *built(const value *items, value count, int boxed) {
    if (count <= CHUNK) {
        list *leaf = new_leaf(count, boxed);
        memcpy(leaf->places, items, (size_t)(count * width(boxed)) * sizeof(value));
        return leaf;
    }
    value half = (count / CHUNK + 1) / 2 * CHUNK;
    value *rest = (value *)items + half * width(boxed);
    return node(built(items, half, boxed), built(rest, count - half, boxed), boxed);
}

static void keep_forever(value v);

// Turns a large leaf into a tree of small ones, without moving it, so that all
// its holders see the tree. They cannot tell: the items are the same. The items
// move to the new leaves, and the memory they were in stays with the node.
static __attribute__((noinline)) void split_large(list *n, int boxed) {
    value half = n->size / 2;
    list *left = built(items_of(n), half, boxed);
    list *right = built(items_of(n) + half * width(boxed), n->size - half, boxed);
    n->left = left;
    n->right = right;
    n->whole = NULL;
    n->height = (left->height > right->height ? left->height : right->height) + 1;
    if (COUNT(HEADER(VAL(n))) == IMMORTAL) {   // part of a constant
        keep_forever(VAL(left));
        keep_forever(VAL(right));
    }
}

static inline void split_up(list *n, int boxed) {
    if (__builtin_expect(n->height == 1 && n->size > CHUNK, 0)) split_large(n, boxed);
}

// A list with the same items, kept in the form `boxed` says.
static const value *run_at(list *n, value index, value *count);

static list *join_lists(list *a, list *b, int boxed);

static list *converted(list *l, int boxed) {
    int from = items_boxed(l);
    // lists that are not flat are left as they are, whichever flag each has
    if (!l || from == boxed || (from <= 1 && boxed <= 1)) return l;
    value size = l->size, wide = width(boxed), count;
    value *items = malloc((size_t)(size * wide) * sizeof(value));
    if (!items) trellis_stop("out of memory");
    for (value at = 0; at < size; at += count) {
        const value *places = run_at(l, at, &count);
        for (value i = 0; i < count; i++) {
            value item = from > 1 ? record_at(places + i * width(from), from) : held_item(places[i], from);
            put_item(items + (at + i) * wide, item, boxed);
            if (boxed > 1) trellis_drop(item);
        }
    }
    list *result = built(items, size, boxed);
    free(items);
    trellis_drop(VAL(l));
    return result;
}

// Everything in `a`, then everything in `b`. A small leaf goes into the leaf
// next to it, so that leaves stay full.
static list *join_lists(list *a, list *b, int boxed) {
    if (!a) return b;
    if (!b) return a;
    if (__builtin_expect(boxed > 1 || items_boxed(a) > 1 || items_boxed(b) > 1, 0)) {
        // where the two differ, the shorter takes the form of the longer
        boxed = items_boxed(a->size >= b->size ? a : b);
        a = converted(a, boxed);
        b = converted(b, boxed);
    }
    split_up(a, boxed);
    split_up(b, boxed);
    list *x, *y;
    if (a->height == 1 && b->height == 1 && a->size + b->size <= CHUNK) {
        list *n = new_leaf(a->size + b->size, boxed);
        copy_items(n->places, items_of(a), a->size, boxed);
        copy_items(n->places + a->size * width(boxed), items_of(b), b->size, boxed);
        trellis_drop(VAL(a));
        trellis_drop(VAL(b));
        return n;
    }
    if (a->height > 1 && (a->height > b->height + 1 || b->height == 1)) {
        open(a, &x, &y);
        return balance(x, join_lists(y, b, boxed), boxed);
    }
    if (b->height > 1 && (b->height > a->height + 1 || a->height == 1)) {
        open(b, &x, &y);
        return balance(join_lists(a, x, boxed), y, boxed);
    }
    return node(a, b, boxed);
}

static list *single(value item, int boxed) {
    list *n = new_leaf(1, boxed);
    put_item(n->places, item, boxed);
    return n;
}

static list *without_first(list *l, int boxed) {
    split_up(l, boxed);
    if (l->height == 1) {
        list *rest = NULL;
        if (l->size > 1) {
            rest = new_leaf(l->size - 1, boxed);
            copy_items(rest->places, items_of(l) + width(boxed), l->size - 1, boxed);
        }
        trellis_drop(VAL(l));
        return rest;
    }
    list *x, *y;
    open(l, &x, &y);
    x = without_first(x, boxed);
    if (!x) return y;
    // a shorter left side is at most two levels short, unless it merges
    return join_lists(x, y, boxed);
}

value trellis_list_length(value l) { return size_of(PTR(list, l)); }

// The leaf that holds position `index`, and where in it that position is.
static inline list *leaf_of(list *n, value *index) {
    if (*index < 0 || *index >= size_of(n)) trellis_stop("list index out of range");
    if (n->height > 1 && n->whole) return n->whole;
    while (n->height > 1) {
        value before = n->left->size;
        if (*index < before) {
            n = n->left;
        } else {
            *index -= before;
            n = n->right;
        }
    }
    return n;
}

// The items of the leaf that holds position `index`, from there to its end.
static const value *run_at(list *n, value index, value *count) {
    n = leaf_of(n, &index);
    *count = n->size - index;
    int boxed = items_boxed(n);
    if (__builtin_expect(boxed <= 1, 1)) return n->places + n->start + index;
    return n->places + (n->start + index) * width(boxed);
}

static value borrowed_item(list *n, value index) {
    n = leaf_of(n, &index);
    return n->places[n->start + index];
}

// Kept out of line, so that reading an item of a list that is not flat stays small.
static __attribute__((noinline)) value record_of(list *n, value index, int boxed) {
    value count;
    return record_at(run_at(n, index, &count), boxed);
}

__attribute__((always_inline)) value trellis_list_get(value l, value index) {
    int boxed = items_boxed(PTR(list, l));
    if (__builtin_expect(boxed > 1, 0)) return record_of(PTR(list, l), index, boxed);
    return held_item(borrowed_item(PTR(list, l), index), boxed);
}

// One word of the record at `index`, which holds no object, read without taking
// the record: nothing is copied from a flat list, and nothing is counted.
__attribute__((always_inline)) value trellis_list_word(value l, value index, value at) {
    list *n = leaf_of(PTR(list, l), &index);
    int boxed = items_boxed(n);
    // neither form is the unlikely one: a loop may read every item of either
    if (boxed > 1) return n->places[(n->start + index) * width(boxed) + at];
    return PTR(value, n->places[n->start + index])[at];
}

// The record at `index` of a list of records that hold no object. From a flat
// list its `words` words are copied to `room`, which is given back. Any other
// list gives the record it holds, with a reference of its own.
__attribute__((always_inline)) value trellis_list_item(value l, value index, value room, value words) {
    list *n = leaf_of(PTR(list, l), &index);
    int boxed = items_boxed(n);
    if (boxed > 1) {
        memcpy(PTR(value, room), n->places + (n->start + index) * width(boxed), (size_t)words * sizeof(value));
        return room;
    }
    value item = n->places[n->start + index];
    trellis_dup(item);
    return item;
}

// The leaf that holds the item at `index`, which is a list in its own right.
value trellis_list_leaf(value l, value index) {
    list *n = PTR(list, l);
    if (index < 0 || index >= size_of(n)) trellis_stop("list index out of range");
    while (n->height > 1) {
        if (index < n->left->size) n = n->left;
        else { index -= n->left->size; n = n->right; }
    }
    trellis_dup(VAL(n));
    return VAL(n);
}

static list *replaced(list *n, value index, value item, int boxed) {
    split_up(n, boxed);
    if (n->height == 1) {
        list *copy = new_leaf(n->size, boxed);
        value wide = width(boxed);
        copy_items(copy->places, items_of(n), index, boxed);
        put_item(copy->places + index * wide, item, boxed);
        copy_items(copy->places + (index + 1) * wide, items_of(n) + (index + 1) * wide, n->size - index - 1, boxed);
        trellis_drop(VAL(n));
        return copy;
    }
    value before = n->left->size;
    list *left, *right;
    open(n, &left, &right);
    if (index < before) return node(replaced(left, index, item, boxed), right, boxed);
    return node(left, replaced(right, index - before, item, boxed), boxed);
}

value trellis_list_update(value l, value index, value item, value boxed) {
    if (index < 0 || index >= size_of(PTR(list, l))) trellis_stop("list index out of range");
    int form = form_of(PTR(list, l), boxed);
    return VAL(replaced(keep(PTR(list, l)), index, held_item(item, form), form));
}

// A list keeps the form it has, whatever the caller says: a flat kind is only
// for one that starts here.
static int appended_form(list *l, value boxed) {
    if (!l) return (int)boxed;
    if (items_boxed(l) > 1) return items_boxed(l);
    return boxed > 1 ? 1 : (int)boxed;
}

value trellis_list_push(value l, value item, value boxed) {
    boxed = appended_form(PTR(list, l), boxed);
    return VAL(join_lists(keep(PTR(list, l)), single(held_item(item, (int)boxed), (int)boxed), (int)boxed));
}

// The `_owned` forms are handed their first argument. Where nothing else holds
// a part of it, that part is changed where it is, which no one can tell from a
// copy. The other arguments are borrowed as before.

static int alone(const void *object) { return COUNT(HEADER(VAL(object))) == 1; }

static value capacity(list *leaf) { return (value)HEADER(VAL(leaf))->words - 3; }

// Puts `item`, already held, at the end of an unshared path, or gives NULL.
static list *pushed_in_place(list *n, value item, value most, int boxed) {
    if (!alone(n)) return NULL;
    if (n->height > 1) {
        list *right = pushed_in_place(n->right, item, CHUNK, boxed);
        if (!right) return NULL;
        n->right = right;
        n->size++;
        return n;
    }
    if (n->size >= most) return NULL;
    if (n->start + n->size == capacity(n)) {
        value room = n->size * 2 < most ? n->size * 2 : most;
        list *larger = new_leaf(room, boxed);
        larger->size = n->size;
        memcpy(larger->places, n->places + n->start, (size_t)n->size * sizeof(value));
        // the items moved, so only the old leaf itself goes
        release(HEADER(VAL(n)));
        n = larger;
    }
    n->places[n->start + n->size++] = item;
    return n;
}

// The same for a flat list, which copies the record's words in. Kept apart, so
// that appending to any other list stays as small as it was.
static list *pushed_flat_in_place(list *n, value item, value most, int boxed) {
    if (!alone(n)) return NULL;
    if (n->height > 1) {
        list *right = pushed_flat_in_place(n->right, item, CHUNK, boxed);
        if (!right) return NULL;
        n->right = right;
        n->size++;
        return n;
    }
    if (n->size >= most) return NULL;
    if ((n->start + n->size + 1) * width(boxed) > capacity(n)) {
        value room = n->size * 2 < most ? n->size * 2 : most;
        list *larger = new_leaf(room, boxed);
        larger->size = n->size;
        memcpy(larger->places, items_of(n), (size_t)(n->size * width(boxed)) * sizeof(value));
        release(HEADER(VAL(n)));
        n = larger;
    }
    put_item(n->places + (n->start + n->size++) * width(boxed), item, boxed);
    return n;
}

static __attribute__((noinline)) value push_flat(list *n, value item, int boxed) {
    if (n) {
        list *changed = pushed_flat_in_place(n, item, FLAT / width(boxed), boxed);
        if (changed) return VAL(changed);
    }
    return VAL(join_lists(n, single(item, boxed), boxed));
}

// whether a list is flat, found with one load where it is not
static int is_flat(const list *n) { return n && HEADER(VAL(n))->info > (1 << 2 | LIST); }

__attribute__((always_inline)) value trellis_list_push_owned(value l, value item, value boxed) {
    list *n = PTR(list, l);
    if (__builtin_expect(boxed > 1 || is_flat(n), 0)) {
        int form = appended_form(n, boxed);
        if (form > 1) return push_flat(n, item, form);
        boxed = form;
    }
    value kept = held(item, (int)boxed);
    if (n) {
        list *changed = pushed_in_place(n, kept, FLAT, (int)boxed);
        if (changed) return VAL(changed);
    }
    // a leaf of its own for the item, joined on, where there was no room
    list *one = (list *)allocate(4 * sizeof(value), LIST, (uint64_t)boxed);
    one->size = one->height = 1;
    one->start = 0;
    one->places[0] = kept;
    return VAL(join_lists(n, one, (int)boxed));
}

static list *replaced_owned(list *n, value index, value item, int boxed) {
    if (!alone(n)) return replaced(n, index, item, boxed);
    if (n->height == 1) {
        if (boxed == 1) trellis_drop(items_of(n)[index]);
        put_item(items_of(n) + index * width(boxed), item, boxed);
    } else if (index < n->left->size) {
        n->left = replaced_owned(n->left, index, item, boxed);
    } else {
        n->right = replaced_owned(n->right, index - n->left->size, item, boxed);
    }
    return n;
}

static __attribute__((noinline)) value update_elsewhere(value l, value index, value item, value boxed) {
    if (index < 0 || index >= size_of(PTR(list, l))) trellis_stop("list index out of range");
    int form = form_of(PTR(list, l), boxed);
    return VAL(replaced_owned(PTR(list, l), index, held_item(item, form), form));
}

// Kept apart from the above, so that writing a number into a list of one leaf
// that nothing else holds is a store where it is called.
__attribute__((always_inline)) value trellis_list_update_owned(value l, value index, value item, value boxed) {
    list *n = PTR(list, l);
    if (!boxed && n && HEADER(VAL(n))->info == LIST && n->height == 1 && alone(n)
        && (uint64_t)index < (uint64_t)n->size) {
        n->places[n->start + index] = item;
        return l;
    }
    return update_elsewhere(l, index, item, boxed);
}

// `trellis_list_update_owned` for a record of `words` words that are no objects,
// written at `room` rather than in an object. A flat list copies the words; any
// other list is given an object holding them.
static __attribute__((noinline)) value set_record_elsewhere(value l, value index, value room, value words) {
    if (is_flat(PTR(list, l))) return trellis_list_update_owned(l, index, room, words << 1);
    value record = trellis_object(words * 8, 0);
    memcpy(PTR(value, record), PTR(value, room), (size_t)words * sizeof(value));
    value result = trellis_list_update_owned(l, index, record, 1);
    trellis_drop(record);
    return result;
}

// Kept apart from the above, so that writing into a flat list of one leaf that
// nothing else holds is a copy where it is called.
__attribute__((always_inline)) value trellis_list_set_record(value l, value index, value room, value words) {
    list *n = PTR(list, l);
    if (is_flat(n) && n->height == 1 && alone(n) && (uint64_t)index < (uint64_t)n->size) {
        memcpy(n->places + (n->start + index) * words, PTR(value, room), (size_t)words * sizeof(value));
        return l;
    }
    return set_record_elsewhere(l, index, room, words);
}

// Everything after the head. An unshared path only moves its start along.
static list *without_first_owned(list *n, int boxed) {
    if (!alone(n)) return without_first(n, boxed);
    if (n->height == 1) {
        if (n->size == 1) {
            trellis_drop(VAL(n));
            return NULL;
        }
        if (boxed == 1) trellis_drop(items_of(n)[0]);
        n->start++;
        n->size--;
        return n;
    }
    list *left = without_first_owned(n->left, boxed), *right = n->right;
    if (left && right->height - left->height <= 1) {
        n->left = left;
        n->size--;
        n->height = (left->height > right->height ? left->height : right->height) + 1;
        return n;
    }
    // the node has to go: what it pointed to is now held here
    release(HEADER(VAL(n)));
    return left ? join_lists(left, right, boxed) : right;
}

value trellis_list_tail_owned(value l) {
    return VAL(without_first_owned(PTR(list, l), items_boxed(PTR(list, l))));
}

value trellis_list_concat_owned(value a, value b) {
    int boxed = items_boxed(PTR(list, a ? a : b));
    list *first = PTR(list, a), *second = PTR(list, b);
    // A small leaf added to a leaf that is ours alone leaves one leaf. Only a small
    // one, or `[x, ...list]`, which comes here too, would copy the whole list.
    if (first && second && first != second && first->height == 1 && second->height == 1 && alone(first)
        && items_boxed(second) <= 1 && boxed <= 1
        && second->size <= CHUNK && first->size + second->size <= FLAT) {
        for (value i = 0; i < second->size; i++) first = pushed_in_place(first, held_item(items_of(second)[i], boxed), FLAT, boxed);
        return VAL(first);
    }
    return VAL(join_lists(first, keep(second), boxed));
}

value trellis_list_concat(value a, value b) {
    int boxed = items_boxed(PTR(list, a ? a : b));
    return VAL(join_lists(keep(PTR(list, a)), keep(PTR(list, b)), boxed));
}

value trellis_list_tail(value l) {
    return VAL(without_first(keep(PTR(list, l)), items_boxed(PTR(list, l))));
}

// `map` for a function that reads the words of each item where they are and
// writes the words of its result straight into the new list, which is flat.
// Items of a flat list are its words; those of another are the records.
typedef value (*item_function)(value from, value to);

__attribute__((always_inline)) value trellis_list_flat_map(value l, value function, value words) {
    list *from = PTR(list, l);
    value size = size_of(from), count;
    if (!size) return 0;
    int in = items_boxed(from), out = (int)words << 1;
    item_function each = (item_function)(uintptr_t)function;
    if (size > FLAT / words) trellis_stop("list too long");
    list *made = new_leaf(size, out);
    value *to = made->places;
    for (value at = 0; at < size; at += count) {
        const value *items = run_at(from, at, &count);
        for (value i = 0; i < count; i++, to += words)
            each(in > 1 ? VAL(items + i * width(in)) : items[i], VAL(to));
    }
    return VAL(made);
}

// The same for a function that takes something from around it, `with`.
typedef value (*item_function_with)(value from, value to, value with);

__attribute__((always_inline)) value trellis_list_flat_map_with(value l, value function, value words, value with) {
    list *from = PTR(list, l);
    value size = size_of(from), count;
    if (!size) return 0;
    int in = items_boxed(from), out = (int)words << 1;
    item_function_with each = (item_function_with)(uintptr_t)function;
    if (size > FLAT / words) trellis_stop("list too long");
    list *made = new_leaf(size, out);
    value *to = made->places;
    for (value at = 0; at < size; at += count) {
        const value *items = run_at(from, at, &count);
        for (value i = 0; i < count; i++, to += words)
            each(in > 1 ? VAL(items + i * width(in)) : items[i], VAL(to), with);
    }
    return VAL(made);
}

// `fold` in the same way: the function is given each item where it is, and what
// has been added up so far, a number or a boolean.
__attribute__((always_inline)) value trellis_list_flat_fold(value l, value function, value sofar) {
    list *from = PTR(list, l);
    value size = size_of(from), count;
    int in = items_boxed(from);
    item_function each = (item_function)(uintptr_t)function;
    for (value at = 0; at < size; at += count) {
        const value *items = run_at(from, at, &count);
        for (value i = 0; i < count; i++)
            sofar = each(in > 1 ? VAL(items + i * width(in)) : items[i], sofar);
    }
    return sofar;
}

typedef value (*item_function_adding)(value, value, value);

__attribute__((always_inline)) value trellis_list_flat_fold_with(value l, value function, value sofar, value with) {
    list *from = PTR(list, l);
    value size = size_of(from), count;
    int in = items_boxed(from);
    item_function_adding each = (item_function_adding)(uintptr_t)function;
    for (value at = 0; at < size; at += count) {
        const value *items = run_at(from, at, &count);
        for (value i = 0; i < count; i++)
            sofar = each(in > 1 ? VAL(items + i * width(in)) : items[i], sofar, with);
    }
    return sofar;
}

// The same where the total is a record of `words` words, none an object. It is
// held here behind the header of a constant, so that counting does nothing to
// it, and `function` writes each new total over the one it is given, having read
// all it reads of that one first.
__attribute__((always_inline)) value trellis_list_flat_fold_words(value l, value function, value sofar,
                                                                  value with, value words) {
    value frame[2 + 8];
    header *held = (header *)frame;
    held->count = IMMORTAL;
    held->words = (uint32_t)words;
    held->info = BLOCK;
    value *total = frame + 2;
    memcpy(total, PTR(value, sofar), (size_t)words * sizeof(value));
    trellis_drop(sofar);
    list *from = PTR(list, l);
    value size = size_of(from), count;
    int in = items_boxed(from);
    item_function_adding each = (item_function_adding)(uintptr_t)function;
    for (value at = 0; at < size; at += count) {
        const value *items = run_at(from, at, &count);
        for (value i = 0; i < count; i++)
            each(in > 1 ? VAL(items + i * width(in)) : items[i], VAL(total), with);
    }
    value made = trellis_object(words * 8, 0);
    memcpy(PTR(value, made), total, (size_t)words * sizeof(value));
    return made;
}

// `filter` in the same way: the items it keeps go into a leaf of the same form as
// the list, copied if it is flat.
typedef value (*item_test)(value, value);

__attribute__((always_inline)) value trellis_list_flat_filter(value l, value function, value with) {
    list *from = PTR(list, l);
    value size = size_of(from), count, found = 0;
    if (!size) return 0;
    int in = items_boxed(from);
    value words = width(in);
    if (size > FLAT / words) trellis_stop("list too long");
    item_test keeps = (item_test)(uintptr_t)function;
    list *made = new_leaf(size, in);
    for (value at = 0; at < size; at += count) {
        const value *items = run_at(from, at, &count);
        for (value i = 0; i < count; i++) {
            const value *item = items + i * words;
            if (!keeps(in > 1 ? VAL(item) : *item, with)) continue;
            if (in == 1) trellis_dup(*item);
            memcpy(made->places + found * words, item, (size_t)words * sizeof(value));
            found++;
        }
    }
    if (found == size) return VAL(made);
    // a leaf of the size it turned out to need, which takes over what was kept
    list *fitted = NULL;
    if (found) {
        fitted = new_leaf(found, in);
        memcpy(fitted->places, made->places, (size_t)(found * words) * sizeof(value));
    }
    made->size = 0;
    trellis_drop(VAL(made));
    return fitted ? VAL(fitted) : 0;
}

// kind: 0 compares words, 1 numbers, 2 strings
static int equal(value a, value b, value kind) {
    if (kind == 1) return as_double(a) == as_double(b);
    if (kind == 2) return compare_strings(a, b) == 0;
    return a == b;
}

value trellis_list_contains(value l, value wanted, value kind) {
    value length = trellis_list_length(l), count;
    for (value at = 0; at < length; at += count) {
        const value *items = run_at(PTR(list, l), at, &count);
        for (value i = 0; i < count; i++)
            if (equal(items[i], wanted, kind)) return 1;
    }
    return 0;
}

value trellis_list_sum_integer(value l) {
    value total = 0, length = trellis_list_length(l), count;
    for (value at = 0; at < length; at += count) {
        const value *items = run_at(PTR(list, l), at, &count);
        for (value i = 0; i < count; i++)
            if (__builtin_add_overflow(total, items[i], &total)) trellis_overflow();
    }
    return total;
}

value trellis_list_sum_number(value l) {
    double total = 0;
    value length = trellis_list_length(l), count, bits;
    for (value at = 0; at < length; at += count) {
        const value *items = run_at(PTR(list, l), at, &count);
        for (value i = 0; i < count; i++) total += as_double(items[i]);
    }
    memcpy(&bits, &total, sizeof bits);
    return bits;
}

value trellis_string_join(value l, value separator) {
    value count = trellis_list_length(l), total = 0;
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
    trellis_dup(VAL(m));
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
    trellis_drop(VAL(m));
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

// ---- the table form

static uint64_t hashed(value key, value kind) {
    static _Thread_local uint64_t seed;
    // differs from run to run, so that keys cannot be chosen to collide
    if (!seed) seed = ((uint64_t)(uintptr_t)&seed ^ (uint64_t)time(NULL) * 0x9E3779B97F4A7C15u) | 1;
    uint64_t h = seed;
    if (kind == 2) {
        string *text = PTR(string, key);
        for (value i = 0; i < text->length; i++) h = (h ^ (unsigned char)text->bytes[i]) * 0x100000001B3u;
    } else {
        h = (h ^ (uint64_t)key) * 0xBF58476D1CE4E5B9u;
    }
    h ^= h >> 31;
    return h ? h : 1;
}

// No key is further than this from where its hash points.
#define PROBES 64

// The slot that holds `key`, or the empty one where it would go, or NULL if it
// is not in the table and there is no room for it near enough.
static slot *found_slot(map *m, value key, uint64_t hash, value kind) {
    uint64_t mask = (uint64_t)m->key - 1;
    for (uint64_t i = hash & mask, probes = 0; probes < PROBES; i = (i + 1) & mask, probes++) {
        slot *at = &SLOTS(m)[i];
        if (!at->hash) return at;
        if (at->hash == hash && (kind == 2 ? compare_strings(at->key, key) == 0 : at->key == key)) return at;
    }
    return NULL;
}

static slot *new_slots(value count) {
    slot *slots = calloc((size_t)count, sizeof(slot));
    if (!slots) trellis_stop("out of memory");
    return slots;
}

static map *new_table(value kind, int boxed) {
    map *m = allocate(sizeof(map), MAP, (uint64_t)boxed);
    m->left = (map *)new_slots(8);
    m->right = 0;
    m->height = -1;
    m->key = 8;
    m->item = kind;
    return m;
}

// Moves the entries to twice the slots. If one would then be too far from where
// its hash points, leaves the table as it was and says no.
static int widened(map *m) {
    value count = m->key * 2;
    slot *slots = new_slots(count);
    uint64_t mask = (uint64_t)count - 1;
    for (value i = 0; i < m->key; i++) {
        slot entry = SLOTS(m)[i];
        if (!entry.hash) continue;
        uint64_t to = entry.hash & mask, probes = 0;
        while (slots[to].hash && ++probes < PROBES) to = (to + 1) & mask;
        if (probes == PROBES) {
            free(slots);
            return 0;
        }
        slots[to] = entry;
    }
    free(SLOTS(m));
    m->left = (map *)slots;
    m->key = count;
    return 1;
}

// Puts an entry that is already held into a table that is ours alone. Says no,
// having done nothing, if it has to become a tree first.
static int table_insert(map *m, value key, value item, value kind, int boxed) {
    if (USED(m) * 2 >= m->key && !widened(m)) return 0;
    uint64_t hash = hashed(key, kind);
    slot *at = found_slot(m, key, hash, kind);
    if (!at) return 0;
    if (at->hash) {
        if (boxed & 1) trellis_drop(at->key);
        if (boxed & 2) trellis_drop(at->item);
    } else {
        m->right = (map *)(uintptr_t)(USED(m) + 1);
    }
    at->hash = hash;
    at->key = key;
    at->item = item;
    return 1;
}

static int by_integer(const void *a, const void *b) {
    value x = ((const slot *)a)->key, y = ((const slot *)b)->key;
    return (x > y) - (x < y);
}

static int by_string(const void *a, const void *b) {
    return compare_strings(((const slot *)a)->key, ((const slot *)b)->key);
}

static map *grown(const slot *entries, value from, value to, int boxed) {
    if (from >= to) return NULL;
    value middle = from + (to - from) / 2;
    return branch(grown(entries, from, middle, boxed), entries[middle].key, entries[middle].item,
                  grown(entries, middle + 1, to, boxed), boxed);
}

// Turns a table into the tree, without moving its root, so that all its
// holders see the tree. They cannot tell: the entries are the same.
static void settle_map(map *m) {
    if (!m || !TABLE(m)) return;
    int boxed = (int)BOXED(HEADER(VAL(m)));
    slot *slots = SLOTS(m);
    value count = 0;
    for (value i = 0; i < m->key; i++)
        if (slots[i].hash) slots[count++] = slots[i];
    qsort(slots, (size_t)count, sizeof(slot), m->item == 2 ? by_string : by_integer);
    value middle = count / 2;
    map *left = grown(slots, 0, middle, boxed), *right = grown(slots, middle + 1, count, boxed);
    m->left = left;
    m->right = right;
    m->key = slots[middle].key;
    m->item = slots[middle].item;
    value a = depth_of(left), b = depth_of(right);
    m->height = (a > b ? a : b) + 1;
    free(slots);
    if (COUNT(HEADER(VAL(m))) == IMMORTAL) {   // part of a constant
        keep_forever(VAL(left));
        keep_forever(VAL(right));
    }
}

static map *inserted(map *m, value key, value item, value kind, int boxed) {
    if (!m) return branch(NULL, key, item, NULL, boxed);
    int side = order(key, m->key, kind);
    parts p = split(m, boxed);
    if (side < 0) return rebalance(inserted(p.left, key, item, kind, boxed), p.key, p.item, p.right, boxed);
    if (side > 0) return rebalance(p.left, p.key, p.item, inserted(p.right, key, item, kind, boxed), boxed);
    if (boxed & 1) trellis_drop(p.key);
    if (boxed & 2) trellis_drop(p.item);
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
    if (boxed & 1) trellis_drop(p.key);
    if (boxed & 2) trellis_drop(p.item);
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
    value *cell = PTR(value, trellis_object(2 * sizeof(value), boxed ? 2 : 0));
    cell[0] = 1;
    cell[1] = held(item, boxed);
    return VAL(cell);
}

value trellis_map_get(value m, value key, value kind) {
    map *n = PTR(map, m);
    int boxed = (map_boxed(n) & 2) != 0;
    if (n && TABLE(n)) {
        slot *at = found_slot(n, key, hashed(key, kind), kind);
        return at && at->hash ? some(at->item, boxed) : NONE;
    }
    while (n) {
        int side = order(key, n->key, kind);
        if (!side) return some(n->item, boxed);
        n = side < 0 ? n->left : n->right;
    }
    return NONE;
}

value trellis_map_insert(value m, value key, value item, value kind, value boxed) {
    value k = held(key, (int)(boxed & 1)), v = held(item, (int)(boxed & 2));
    settle_map(PTR(map, m));
    return VAL(inserted(keep_map(PTR(map, m)), k, v, kind, (int)boxed));
}

// `key` and `item` are already held, and `m` is handed over.
static map *inserted_owned(map *m, value key, value item, value kind, int boxed) {
    settle_map(m);
    if (!m || COUNT(HEADER(VAL(m))) != 1) {
        return inserted(m, key, item, kind, boxed);
    }
    int side = order(key, m->key, kind);
    if (!side) {
        if (boxed & 1) trellis_drop(m->key);
        if (boxed & 2) trellis_drop(m->item);
        m->key = key;
        m->item = item;
        return m;
    }
    if (side < 0) m->left = inserted_owned(m->left, key, item, kind, boxed);
    else m->right = inserted_owned(m->right, key, item, kind, boxed);
    value a = depth_of(m->left), b = depth_of(m->right);
    if (a - b <= 1 && b - a <= 1) {
        m->height = (a > b ? a : b) + 1;
        return m;
    }
    // out of balance: take the node apart and put it together again
    map *result = rebalance(m->left, m->key, m->item, m->right, boxed);
    release(HEADER(VAL(m)));
    return result;
}

value trellis_map_insert_owned(value m, value key, value item, value kind, value boxed) {
    value k = held(key, (int)(boxed & 1)), v = held(item, (int)(boxed & 2));
    map *n = PTR(map, m);
    if (!n) n = new_table(kind, (int)boxed);
    if (TABLE(n) && COUNT(HEADER(VAL(n))) == 1 && table_insert(n, k, v, kind, (int)boxed))
        return VAL(n);
    return VAL(inserted_owned(n, k, v, kind, (int)boxed));
}

value trellis_map_remove(value m, value key, value kind) {
    settle_map(PTR(map, m));
    return VAL(removed(keep_map(PTR(map, m)), key, kind, map_boxed(PTR(map, m))));
}

static list *keys_into(map *m, list *result, int boxed) {
    if (!m) return result;
    result = keys_into(m->left, result, boxed);
    result = join_lists(result, single(held(m->key, boxed), boxed), boxed);
    return keys_into(m->right, result, boxed);
}

value trellis_map_keys(value m) {
    settle_map(PTR(map, m));
    return VAL(keys_into(PTR(map, m), NULL, map_boxed(PTR(map, m)) & 1));
}

// ---- decode
//
// `decode<T>` reads JSON into a value of type T. The compiler describes T with
// constant words: the kind, then what that kind needs.

enum { S_INTEGER, S_NUMBER, S_BOOLEAN, S_STRING, S_RANGE, S_WHERE, S_LIST, S_RECORD, S_SINGLE };
#define NESTING 500

typedef struct {
    const char *at, *end, *start;
    char path[256];
    size_t path_length;
    value problems;     // a Trellis list of strings
} reader;

static void gap(reader *r) {
    while (r->at < r->end && (*r->at == ' ' || *r->at == '\n' || *r->at == '\t' || *r->at == '\r')) r->at++;
}

static int eat(reader *r, char c) {
    gap(r);
    if (r->at >= r->end || *r->at != c) return 0;
    r->at++;
    return 1;
}

static int hex_digit(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int four_digits(const char *p, const char *end) {
    if (end - p < 4) return -1;
    int total = 0;
    for (int i = 0; i < 4; i++) {
        int digit = hex_digit(p[i]);
        if (digit < 0) return -1;
        total = total * 16 + digit;
    }
    return total;
}

static size_t utf8(unsigned code, char *out) {
    if (code < 0x80) { out[0] = (char)code; return 1; }
    if (code < 0x800) {
        out[0] = (char)(0xC0 | code >> 6);
        out[1] = (char)(0x80 | (code & 63));
        return 2;
    }
    if (code < 0x10000) {
        out[0] = (char)(0xE0 | code >> 12);
        out[1] = (char)(0x80 | (code >> 6 & 63));
        out[2] = (char)(0x80 | (code & 63));
        return 3;
    }
    out[0] = (char)(0xF0 | code >> 18);
    out[1] = (char)(0x80 | (code >> 12 & 63));
    out[2] = (char)(0x80 | (code >> 6 & 63));
    out[3] = (char)(0x80 | (code & 63));
    return 4;
}

// Reads a JSON string. With `out`, also gives its bytes, which are never more
// than were written. Returns 0 if it is not a string.
static int json_string(reader *r, char *out, size_t *length) {
    size_t n = 0;
    char scratch[4];
    if (!eat(r, '"')) return 0;
    while (r->at < r->end) {
        unsigned char c = (unsigned char)*r->at++;
        if (c == '"') {
            if (length) *length = n;
            return 1;
        }
        if (c < 32) return 0;
        if (c != '\\') {
            if (out) out[n] = (char)c;
            n++;
            continue;
        }
        if (r->at >= r->end) return 0;
        char escaped = *r->at++;
        unsigned code;
        if (escaped == 'u') {
            int first = four_digits(r->at, r->end);
            if (first < 0) return 0;
            r->at += 4;
            code = (unsigned)first;
            if (code >= 0xD800 && code < 0xDC00 && r->end - r->at >= 6 && r->at[0] == '\\' && r->at[1] == 'u') {
                int second = four_digits(r->at + 2, r->end);
                if (second >= 0xDC00 && second < 0xE000) {
                    code = 0x10000 + ((code - 0xD800) << 10) + (unsigned)(second - 0xDC00);
                    r->at += 6;
                }
            }
            if (code >= 0xD800 && code < 0xE000) code = 0xFFFD;
        } else if (escaped == '"' || escaped == '\\' || escaped == '/') code = (unsigned char)escaped;
        else if (escaped == 'b') code = '\b';
        else if (escaped == 'f') code = '\f';
        else if (escaped == 'n') code = '\n';
        else if (escaped == 'r') code = '\r';
        else if (escaped == 't') code = '\t';
        else return 0;
        n += utf8(code, out ? out + n : scratch);
    }
    return 0;
}

static int digits(reader *r) {
    const char *from = r->at;
    while (r->at < r->end && *r->at >= '0' && *r->at <= '9') r->at++;
    return r->at > from;
}

// Reads a JSON number; `whole` says it has no fraction or exponent.
static int json_number(reader *r, int *whole) {
    gap(r);
    *whole = 1;
    if (r->at < r->end && *r->at == '-') r->at++;
    if (r->at < r->end && *r->at == '0') r->at++;
    else if (!digits(r)) return 0;
    if (r->at < r->end && *r->at == '.') {
        r->at++;
        *whole = 0;
        if (!digits(r)) return 0;
    }
    if (r->at < r->end && (*r->at == 'e' || *r->at == 'E')) {
        r->at++;
        *whole = 0;
        if (r->at < r->end && (*r->at == '+' || *r->at == '-')) r->at++;
        if (!digits(r)) return 0;
    }
    return 1;
}

static int word(reader *r, const char *wanted) {
    gap(r);
    size_t n = strlen(wanted);
    if ((size_t)(r->end - r->at) < n || memcmp(r->at, wanted, n) != 0) return 0;
    r->at += n;
    return 1;
}

// Passes over one value, and says whether it is well formed.
static int skip(reader *r, int depth) {
    int whole;
    if (depth > NESTING) return 0;
    gap(r);
    if (r->at >= r->end) return 0;
    char c = *r->at;
    if (c == '"') return json_string(r, NULL, NULL);
    if (c == '[' || c == '{') {
        char close = c == '[' ? ']' : '}';
        r->at++;
        if (eat(r, close)) return 1;
        do {
            if (c == '{' && !(json_string(r, NULL, NULL) && eat(r, ':'))) return 0;
            if (!skip(r, depth + 1)) return 0;
        } while (eat(r, ','));
        return eat(r, close);
    }
    if (word(r, "true") || word(r, "false") || word(r, "null")) return 1;
    return json_number(r, &whole);
}

static void problem(reader *r, const char *what, const char *detail) {
    char message[600];
    int n = r->path_length
        ? snprintf(message, sizeof message, "%s: %s%s", r->path, what, detail)
        : snprintf(message, sizeof message, "%s%s", what, detail);
    if (n >= (int)sizeof message) n = (int)sizeof message - 1;
    value text = new_string(message, n);
    value longer = trellis_list_push(r->problems, text, 1);
    trellis_drop(r->problems);
    trellis_drop(text);
    r->problems = longer;
}

static size_t path_add(reader *r, const char *format, const char *name, long long index) {
    size_t before = r->path_length;
    size_t room = sizeof r->path - before;
    int n = name ? snprintf(r->path + before, room, format, name)
                 : snprintf(r->path + before, room, format, index);
    r->path_length = n >= (int)room ? sizeof r->path - 1 : before + (size_t)n;
    return before;
}

static void path_back(reader *r, size_t length) {
    r->path_length = length;
    r->path[length] = 0;
}

static int holds_object(const value *shape) {
    while (shape[0] == S_WHERE) shape = PTR(value, shape[3]);
    return shape[0] == S_STRING || shape[0] == S_LIST || shape[0] == S_RECORD;
}

// A record's shape is its number of fields and then, for each, its name, its
// shape, and the number of words it takes if it is laid out in the record, or 0.
static const value *record_shape(const value *shape) {
    while (shape[0] == S_WHERE) shape = PTR(value, shape[3]);
    return shape;
}

// how many words a record of this shape has, and which of them are objects
// How many words a field adds to a record, given what its shape says of it: the
// words of a record laid out there, -1 or -2 for a `single` in the low or high
// half of a word, or 0 for one word of anything else.
static value field_words(value kind) {
    return kind > 0 ? kind : kind == -2 ? 0 : 1;
}

static value record_words(const value *shape, value *mask) {
    value at = 0;
    *mask = 0;
    for (value i = 0; i < shape[1]; i++) {
        const value *field = PTR(value, shape[3 + 3 * i]);
        if (shape[4 + 3 * i] == -2) continue;        // shares the word before
        if (shape[4 + 3 * i] > 0) {
            value inner;
            value words = record_words(record_shape(field), &inner);
            *mask |= inner << at;
            at += words;
        } else {
            if (holds_object(field)) *mask |= (value)1 << at;
            at++;
        }
    }
    return at;
}

static int expected(reader *r, const char *what) {
    problem(r, "expected ", what);
    skip(r, 0);
    return 0;
}

// Reads one value of the shape, from text already known to be well formed. On
// success `*out` is the value, owned by the caller.
static int decode_value(reader *r, const value *shape, value *out) {
    int whole;
    gap(r);
    const char *from = r->at;
    char first = *from;
    int numeric = first == '-' || (first >= '0' && first <= '9');
    switch (shape[0]) {
    case S_INTEGER:
    case S_RANGE: {
        if (!numeric) return expected(r, "an integer");
        json_number(r, &whole);
        if (!whole) { problem(r, "expected ", "an integer"); return 0; }
        errno = 0;
        long long n = strtoll(from, NULL, 10);
        if (errno) { problem(r, "the integer is too large", ""); return 0; }
        if (shape[0] == S_RANGE && (n < shape[1] || n > shape[2])) {
            char limits[64];
            snprintf(limits, sizeof limits, "%lld to %lld", (long long)shape[1], (long long)shape[2]);
            problem(r, "has to be from ", limits);
            return 0;
        }
        *out = n;
        return 1;
    }
    case S_NUMBER: {
        if (!numeric) return expected(r, "a number");
        json_number(r, &whole);
        double d = strtod(from, NULL);
        memcpy(out, &d, sizeof d);
        return 1;
    }
    // held as the double equal to the nearest float
    case S_SINGLE: {
        if (!numeric) return expected(r, "a number");
        json_number(r, &whole);
        double d = (float)strtod(from, NULL);
        memcpy(out, &d, sizeof d);
        return 1;
    }
    case S_BOOLEAN:
        if (word(r, "true")) { *out = 1; return 1; }
        if (word(r, "false")) { *out = 0; return 1; }
        return expected(r, "a boolean");
    case S_STRING: {
        if (first != '"') return expected(r, "a string");
        reader measure = *r;
        size_t n = 0;
        json_string(&measure, NULL, &n);
        string *s = string_of_length((value)n);
        json_string(r, s->bytes, &n);
        *out = VAL(s);
        return 1;
    }
    case S_WHERE: {
        const value *base = PTR(value, shape[3]);
        value found;
        if (!decode_value(r, base, &found)) return 0;
        value (*check)(value) = (value (*)(value))(uintptr_t)shape[1];
        if (!check(found)) {
            problem(r, "does not pass ", PTR(string, shape[2])->bytes);
            if (holds_object(base)) trellis_drop(found);
            return 0;
        }
        *out = found;
        return 1;
    }
    case S_LIST: {
        if (first != '[') return expected(r, "a list");
        const value *item = PTR(value, shape[1]);
        int boxed = holds_object(item), ok = 1;
        value items = 0;
        long long index = 0;
        r->at++;
        if (!eat(r, ']')) {
            do {
                value found;
                size_t before = path_add(r, "[%lld]", NULL, index++);
                if (!decode_value(r, item, &found)) ok = 0;
                else {
                    value longer = trellis_list_push(items, found, boxed);
                    trellis_drop(items);
                    if (boxed) trellis_drop(found);
                    items = longer;
                }
                path_back(r, before);
            } while (eat(r, ','));
            eat(r, ']');
        }
        if (!ok) { trellis_drop(items); return 0; }
        *out = items;
        return 1;
    }
    case S_RECORD: {
        if (first != '{') return expected(r, "an object");
        value count = shape[1], mask;
        value total = record_words(shape, &mask);
        value record = trellis_object(8 * total, mask);
        value *fields = PTR(value, record);
        char *seen = calloc((size_t)count + 1, 1);
        if (!seen) trellis_stop("out of memory");
        for (value i = 0; i < total; i++) fields[i] = 0;
        int ok = 1;
        r->at++;
        if (!eat(r, '}')) {
            do {
                reader measure = *r;
                size_t n = 0;
                json_string(&measure, NULL, &n);
                char *key = malloc((size_t)(measure.at - r->at) + 1);
                if (!key) trellis_stop("out of memory");
                json_string(r, key, &n);
                eat(r, ':');
                value i = 0;
                for (; i < count; i++) {
                    string *name = PTR(string, shape[2 + 3 * i]);
                    if ((size_t)name->length == n && memcmp(name->bytes, key, n) == 0) break;
                }
                free(key);
                if (i == count) { skip(r, 0); continue; }   // a field T lacks
                const value *wanted = PTR(value, shape[3 + 3 * i]);
                size_t before = path_add(r, r->path_length ? ".%s" : "%s", PTR(string, shape[2 + 3 * i])->bytes, 0);
                value found;
                if (!decode_value(r, wanted, &found)) ok = 0;
                else {
                    value at = 0;
                    value kind = shape[4 + 3 * i];
                    for (value j = 0; j < i; j++) at += field_words(shape[4 + 3 * j]);
                    if (kind == -2) at--;
                    value words = kind > 0 ? kind : 1;
                    // the field may have been written twice
                    for (value j = at; j < at + words; j++)
                        if (mask >> j & 1) trellis_drop(fields[j]);
                    if (kind < 0) {
                        float narrow = (float)as_double(found);
                        memcpy((char *)&fields[at] + (kind == -2 ? 4 : 0), &narrow, sizeof narrow);
                    } else if (!kind) {
                        fields[at] = found;
                    } else {
                        // the record read for the field is taken apart
                        memcpy(fields + at, PTR(value, found), (size_t)words * sizeof(value));
                        for (value j = at; j < at + words; j++)
                            if (mask >> j & 1) trellis_dup(fields[j]);
                        trellis_drop(found);
                    }
                }
                seen[i] = 1;
                path_back(r, before);
            } while (eat(r, ','));
            eat(r, '}');
        }
        for (value i = 0; i < count; i++) {
            if (seen[i]) continue;
            size_t before = path_add(r, r->path_length ? ".%s" : "%s", PTR(string, shape[2 + 3 * i])->bytes, 0);
            problem(r, "is missing", "");
            path_back(r, before);
            ok = 0;
        }
        free(seen);
        if (!ok) { trellis_drop(record); return 0; }
        *out = record;
        return 1;
    }
    }
    trellis_stop("unknown shape");
}

// `Valid(value)` or `Invalid(problems)`. The text is only borrowed.
value trellis_decode(value text, value shape) {
    string *s = PTR(string, text);
    reader r = {0};
    r.start = r.at = s->bytes;
    r.end = s->bytes + s->length;
    reader check = r;
    int formed = skip(&check, 0);
    gap(&check);
    value found = 0;
    int ok = 0, boxed = 0;
    if (!formed || check.at != check.end) {
        char where[32];
        snprintf(where, sizeof where, "%lld", (long long)(check.at - check.start));
        problem(&r, "not valid JSON at byte ", where);
    } else {
        ok = decode_value(&r, PTR(value, shape), &found);
        boxed = holds_object(PTR(value, shape));
        // a record can fail only as a whole, so a value means no problems
    }
    value result = trellis_object(16, ok ? (boxed ? 2 : 0) : 2);
    value *words = PTR(value, result);
    words[0] = ok ? 0 : 1;
    words[1] = ok ? found : r.problems;
    return result;
}

// The text being written by `encode`.
typedef struct {
    char *bytes;
    size_t length, room;
} writer;

static void put(writer *w, const char *bytes, size_t n) {
    if (w->length + n > w->room) {
        while (w->length + n > w->room) w->room = w->room ? 2 * w->room : 64;
        w->bytes = realloc(w->bytes, w->room);
        if (!w->bytes) trellis_stop("out of memory");
    }
    memcpy(w->bytes + w->length, bytes, n);
    w->length += n;
}

static void put_string(writer *w, value text) {
    string *s = PTR(string, text);
    put(w, "\"", 1);
    for (value i = 0; i < s->length; i++) {
        unsigned char c = (unsigned char)s->bytes[i];
        if (c == '"' || c == '\\') { put(w, "\\", 1); put(w, s->bytes + i, 1); }
        else if (c == '\n') put(w, "\\n", 2);
        else if (c == '\r') put(w, "\\r", 2);
        else if (c == '\t') put(w, "\\t", 2);
        else if (c < 32) {
            char code[8];
            put(w, code, (size_t)snprintf(code, sizeof code, "\\u%04x", c));
        } else put(w, s->bytes + i, 1);
    }
    put(w, "\"", 1);
}

static void encode_value(writer *w, value found, const value *shape);

// `fields` is where the record's words are, on their own or inside another
static void encode_record(writer *w, const value *fields, const value *shape) {
    value at = 0;
    put(w, "{", 1);
    for (value i = 0; i < shape[1]; i++) {
        const value *field = PTR(value, shape[3 + 3 * i]);
        if (i) put(w, ",", 1);
        put_string(w, shape[2 + 3 * i]);
        put(w, ":", 1);
        if (shape[4 + 3 * i] < 0) {
            int high = shape[4 + 3 * i] == -2;
            float narrow;
            memcpy(&narrow, (const char *)&fields[high ? at - 1 : at++] + (high ? 4 : 0), sizeof narrow);
            double wide = narrow;
            value bits;
            memcpy(&bits, &wide, sizeof bits);
            encode_value(w, bits, field);
        } else if (shape[4 + 3 * i]) {
            encode_record(w, fields + at, record_shape(field));
            at += shape[4 + 3 * i];
        } else {
            encode_value(w, fields[at++], field);
        }
    }
    put(w, "}", 1);
}

static void encode_value(writer *w, value found, const value *shape) {
    switch (shape[0]) {
    case S_INTEGER:
    case S_RANGE:
    case S_NUMBER: {
        // JSON has no infinity and nothing for "not a number"
        if (shape[0] == S_NUMBER && !isfinite(as_double(found))) { put(w, "null", 4); return; }
        value text = shape[0] == S_NUMBER ? trellis_number_to_string(found) : trellis_integer_to_string(found);
        put(w, PTR(string, text)->bytes, (size_t)PTR(string, text)->length);
        trellis_drop(text);
        return;
    }
    case S_SINGLE: {
        if (!isfinite(as_double(found))) { put(w, "null", 4); return; }
        value text = trellis_single_to_string(found);
        put(w, PTR(string, text)->bytes, (size_t)PTR(string, text)->length);
        trellis_drop(text);
        return;
    }
    case S_BOOLEAN:
        if (found) put(w, "true", 4);
        else put(w, "false", 5);
        return;
    case S_STRING:
        put_string(w, found);
        return;
    case S_WHERE:
        encode_value(w, found, PTR(value, shape[3]));
        return;
    case S_LIST: {
        value count = trellis_list_length(found);
        put(w, "[", 1);
        for (value i = 0; i < count; i++) {
            if (i) put(w, ",", 1);
            value item = trellis_list_get(found, i);
            encode_value(w, item, PTR(value, shape[1]));
            if (items_boxed(PTR(list, found))) trellis_drop(item);
        }
        put(w, "]", 1);
        return;
    }
    case S_RECORD:
        encode_record(w, PTR(value, found), shape);
        return;
    }
    trellis_stop("unknown shape");
}

// `encode(value)`, the value as JSON. The value is only borrowed.
value trellis_encode(value found, value shape) {
    writer w = {0};
    encode_value(&w, found, PTR(value, shape));
    value text = new_string(w.bytes, (value)w.length);
    free(w.bytes);
    return text;
}

// ---- the outside world

static int argument_count;
static char **argument_values;

static value some_owned(value item) {
    value result = some(item, 1);
    trellis_drop(item);
    return result;
}

value trellis_files_read(value path) {
    FILE *file = fopen(PTR(string, path)->bytes, "rb");
    if (!file) return NONE;
    size_t length = 0, capacity = 4096, got;
    char *bytes = malloc(capacity);
    while (bytes && (got = fread(bytes + length, 1, capacity - length, file)) > 0) {
        length += got;
        if (length == capacity) bytes = realloc(bytes, capacity *= 2);
    }
    if (!bytes) trellis_stop("out of memory");
    int failed = ferror(file);
    fclose(file);
    value result = failed ? NONE : some_owned(new_string(bytes, (value)length));
    free(bytes);
    return result;
}

value trellis_files_write(value path, value contents) {
    FILE *file = fopen(PTR(string, path)->bytes, "wb");
    if (!file) return 0;
    string *s = PTR(string, contents);
    int ok = fwrite(s->bytes, 1, (size_t)s->length, file) == (size_t)s->length;
    return (fclose(file) == 0) && ok;
}

value trellis_process_arguments(void) {
    list *result = NULL;
    for (int i = 1; i < argument_count; i++) {
        value one = new_string(argument_values[i], (value)strlen(argument_values[i]));
        result = join_lists(result, single(one, 1), 1);
    }
    return VAL(result);
}

value trellis_process_print(value s) {
    fwrite(PTR(string, s)->bytes, 1, (size_t)PTR(string, s)->length, stdout);
    return 0;
}

value trellis_process_exit(value status) {
    fflush(stdout);
    exit((int)status);
}

// ---- random numbers and clocks

static void random_bytes(unsigned char *out, size_t count) {
    while (count) {
        size_t some = count > 256 ? 256 : count;   // the most one call gives
        if (getentropy(out, some)) trellis_stop("the system gave no random bytes");
        out += some;
        count -= some;
    }
}

static value hex_of(const unsigned char *bytes, size_t count) {
    string *s = string_of_length((value)count * 2);
    for (size_t i = 0; i < count; i++) {
        s->bytes[2 * i] = "0123456789abcdef"[bytes[i] >> 4];
        s->bytes[2 * i + 1] = "0123456789abcdef"[bytes[i] & 15];
    }
    return VAL(s);
}

value trellis_random_between(value low, value high) {
    if (high <= low) trellis_stop("there is no number between those");
    uint64_t span = (uint64_t)high - (uint64_t)low, drawn;
    // draws below this would make the low numbers more likely than the rest
    uint64_t skip = (0 - span) % span;
    do random_bytes((unsigned char *)&drawn, sizeof drawn); while (drawn < skip);
    return (value)((uint64_t)low + drawn % span);
}

value trellis_random_hex(value count) {
    if (count < 0 || count > 1 << 20) trellis_stop("random bytes are asked for up to 1048576 at a time");
    unsigned char *bytes = malloc((size_t)count + 1);
    if (!bytes) trellis_stop("out of memory");
    random_bytes(bytes, (size_t)count);
    value result = hex_of(bytes, (size_t)count);
    free(bytes);
    return result;
}

static value clock_reading(clockid_t which, int64_t per_second) {
    struct timespec now;
    if (clock_gettime(which, &now)) trellis_stop("the clock cannot be read");
    return (value)now.tv_sec * per_second + now.tv_nsec / (1000000000 / per_second);
}

value trellis_clock_now(void) { return clock_reading(CLOCK_REALTIME, 1000); }
value trellis_clock_ticks(void) { return clock_reading(CLOCK_MONOTONIC, 1000000); }

value trellis_clock_sleep(value milliseconds) {
#ifdef __wasm__
    (void)milliseconds;
    trellis_stop("sleep is not supported in WebAssembly yet");
#else
    if (milliseconds <= 0) return 0;
    fflush(stdout);
    struct timespec left = { milliseconds / 1000, (milliseconds % 1000) * 1000000 };
    while (nanosleep(&left, &left) && errno == EINTR) {}
    return 0;
#endif
}

// ---- hashing: SHA-256 (FIPS 180-4), HMAC (RFC 2104) and PBKDF2 (RFC 8018)

typedef struct {
    uint32_t state[8];
    uint64_t length;            // bytes taken in
    unsigned char block[64];
} sha256;

static const uint32_t sha256_constants[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
};

static uint32_t turned(uint32_t x, int by) { return x >> by | x << (32 - by); }

static void sha256_block(uint32_t *state, const unsigned char *block) {
    uint32_t w[64], v[8];
    for (int i = 0; i < 16; i++)
        w[i] = (uint32_t)block[4 * i] << 24 | (uint32_t)block[4 * i + 1] << 16
             | (uint32_t)block[4 * i + 2] << 8 | block[4 * i + 3];
    for (int i = 16; i < 64; i++)
        w[i] = w[i - 16] + (turned(w[i - 15], 7) ^ turned(w[i - 15], 18) ^ w[i - 15] >> 3)
             + w[i - 7] + (turned(w[i - 2], 17) ^ turned(w[i - 2], 19) ^ w[i - 2] >> 10);
    memcpy(v, state, sizeof v);
    for (int i = 0; i < 64; i++) {
        uint32_t first = v[7] + (turned(v[4], 6) ^ turned(v[4], 11) ^ turned(v[4], 25))
                       + ((v[4] & v[5]) ^ (~v[4] & v[6])) + sha256_constants[i] + w[i];
        uint32_t second = (turned(v[0], 2) ^ turned(v[0], 13) ^ turned(v[0], 22))
                        + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
        memmove(v + 1, v, 7 * sizeof *v);
        v[4] += first;
        v[0] = first + second;
    }
    for (int i = 0; i < 8; i++) state[i] += v[i];
}

static void sha256_start(sha256 *h) {
    static const uint32_t start[8] = { 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                                       0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19 };
    memcpy(h->state, start, sizeof start);
    h->length = 0;
}

static void sha256_add(sha256 *h, const void *data, size_t count) {
    const unsigned char *from = data;
    while (count) {
        size_t at = h->length % 64, some = 64 - at < count ? 64 - at : count;
        memcpy(h->block + at, from, some);
        h->length += some;
        from += some;
        count -= some;
        if (h->length % 64 == 0) sha256_block(h->state, h->block);
    }
}

static void sha256_end(sha256 *h, unsigned char out[32]) {
    uint64_t bits = h->length * 8;
    unsigned char mark = 0x80, zero = 0, size[8];
    sha256_add(h, &mark, 1);
    while (h->length % 64 != 56) sha256_add(h, &zero, 1);
    for (int i = 0; i < 8; i++) size[i] = (unsigned char)(bits >> (56 - 8 * i));
    sha256_add(h, size, 8);
    for (int i = 0; i < 32; i++) out[i] = (unsigned char)(h->state[i / 4] >> (24 - 8 * (i % 4)));
}

// HMAC's two hashes, each already past its pad, so that they can be used again
typedef struct { sha256 inner, outer; } hmac;

static void hmac_start(hmac *h, value key) {
    string *k = PTR(string, key);
    unsigned char block[64] = { 0 }, pad[64];
    if (k->length > 64) {
        sha256 long_key;
        sha256_start(&long_key);
        sha256_add(&long_key, k->bytes, (size_t)k->length);
        sha256_end(&long_key, block);
    } else {
        memcpy(block, k->bytes, (size_t)k->length);
    }
    for (int i = 0; i < 64; i++) pad[i] = block[i] ^ 0x36;
    sha256_start(&h->inner);
    sha256_add(&h->inner, pad, 64);
    for (int i = 0; i < 64; i++) pad[i] = block[i] ^ 0x5c;
    sha256_start(&h->outer);
    sha256_add(&h->outer, pad, 64);
}

static void hmac_of(const hmac *h, const void *data, size_t count, const void *more, size_t extra,
                    unsigned char out[32]) {
    sha256 inner = h->inner, outer = h->outer;
    sha256_add(&inner, data, count);
    sha256_add(&inner, more, extra);
    sha256_end(&inner, out);
    sha256_add(&outer, out, 32);
    sha256_end(&outer, out);
}

value trellis_crypto_digest(value text) {
    string *s = PTR(string, text);
    sha256 h;
    unsigned char out[32];
    sha256_start(&h);
    sha256_add(&h, s->bytes, (size_t)s->length);
    sha256_end(&h, out);
    return hex_of(out, 32);
}

value trellis_crypto_mac(value key, value message) {
    hmac h;
    unsigned char out[32];
    hmac_start(&h, key);
    hmac_of(&h, PTR(string, message)->bytes, (size_t)PTR(string, message)->length, "", 0, out);
    return hex_of(out, 32);
}

// the first block of PBKDF2, which is all that 32 bytes need
value trellis_crypto_derive(value password, value salt, value rounds) {
    if (rounds < 1) trellis_stop("pbkdf2Sha256 needs at least one round");
    hmac h;
    unsigned char next[32], out[32];
    static const unsigned char one[4] = { 0, 0, 0, 1 };
    hmac_start(&h, password);
    hmac_of(&h, PTR(string, salt)->bytes, (size_t)PTR(string, salt)->length, one, 4, next);
    memcpy(out, next, 32);
    for (value i = 1; i < rounds; i++) {
        hmac_of(&h, next, 32, "", 0, next);
        for (int j = 0; j < 32; j++) out[j] ^= next[j];
    }
    return hex_of(out, 32);
}

value trellis_crypto_equals(value left, value right) {
    string *a = PTR(string, left), *b = PTR(string, right);
    if (a->length != b->length) return 0;
    volatile unsigned char differ = 0;
    for (value i = 0; i < a->length; i++) differ |= (unsigned char)(a->bytes[i] ^ b->bytes[i]);
    return differ == 0;
}

// ---- native code
//
// What a C function gave, made into a Trellis value. A string is copied, and what
// C returned stays C's own.

value trellis_native_string(const char *bytes) {
    if (!bytes) trellis_stop("a C function returned NULL for a string");
    return new_string(bytes, (value)strlen(bytes));
}

value trellis_native_pointer(void *found) {
    if (!found) trellis_stop("a C function returned NULL for a Pointer");
    return VAL(found);
}

value trellis_native_option_string(const char *bytes) {
    return bytes ? some_owned(new_string(bytes, (value)strlen(bytes))) : NONE;
}

value trellis_native_option_pointer(void *found) { return found ? some(VAL(found), 0) : NONE; }

void trellis_native_returned(void) { trellis_stop("a C function for a final operation returned"); }

// ---- the web page
//
// The `Page` operations, for a program built with -DTRELLIS_PAGE and run by
// web/loader.js. Strings cross as an address and a length. `wait` pauses the
// whole program until something happens.

#ifdef TRELLIS_PAGE
#define FROM_PAGE(name) __attribute__((import_module("page"), import_name(name)))
FROM_PAGE("put") void page_put(const char *, int);
FROM_PAGE("wait") int page_wait(void);
FROM_PAGE("length") int page_length(int);
FROM_PAGE("copy") void page_copy(int, char *);
FROM_PAGE("fetch") void page_fetch(const char *, int, const char *, int);
FROM_PAGE("keep") void page_keep(const char *, int, const char *, int);
FROM_PAGE("kept") int page_kept(const char *, int);
FROM_PAGE("address") void page_address(void);
FROM_PAGE("go") void page_go(const char *, int);

#define GIVEN(s) PTR(string, s)->bytes, (int)PTR(string, s)->length

static value page_part(int at) {
    string *s = string_of_length(page_length(at));
    page_copy(at, s->bytes);
    return VAL(s);
}

value trellis_page_put(value html) { page_put(GIVEN(html)); return 0; }

value trellis_page_wait(void) {
    int count = page_wait();
    value parts = 0;
    for (int i = 0; i < count; i++) {
        value part = page_part(i);
        value longer = trellis_list_push(parts, part, 1);
        trellis_drop(parts);
        trellis_drop(part);
        parts = longer;
    }
    return parts;
}

value trellis_page_fetch(value tag, value url) { page_fetch(GIVEN(tag), GIVEN(url)); return 0; }
value trellis_page_keep(value name, value text) { page_keep(GIVEN(name), GIVEN(text)); return 0; }

value trellis_page_kept(value name) {
    if (!page_kept(GIVEN(name))) return NONE;
    return some_owned(page_part(0));
}

value trellis_page_address(void) {
    page_address();
    return page_part(0);
}

value trellis_page_go(value address) { page_go(GIVEN(address)); return 0; }
#else
static _Noreturn void no_page(void) { trellis_stop("Page works only in a program built with --web"); }
value trellis_page_put(value html) { (void)html; no_page(); }
value trellis_page_wait(void) { no_page(); }
value trellis_page_fetch(value tag, value url) { (void)tag; (void)url; no_page(); }
value trellis_page_keep(value name, value text) { (void)name; (void)text; no_page(); }
value trellis_page_kept(value name) { (void)name; no_page(); }
value trellis_page_address(void) { no_page(); }
value trellis_page_go(value address) { (void)address; no_page(); }
#endif

// ---- tasks
//
// `spawn` puts a task in a queue that a few threads take from. A task no thread
// has taken when it is awaited runs right there, as an ordinary call. A task
// that has its own thread and performs an operation handled outside it sends a
// request, and whoever awaits it performs the operation and answers. So a
// program does the same things in the same order however many threads there
// are, unless it asks which task ends first.
//
// The program holds a task through a handle, a counted object. When the last
// holder lets go, the task is cancelled, and whichever of the handle and the
// thread is done with the task last frees it.

enum { QUEUED, INLINE, RUNNING, ASKING, SERVING, DONE, STOPPED };

typedef struct task {
    value thunk;          // the task's own reference
    value result;
    value request;        // a function that performs what the task asked for
    value answer;
    value id;
    const char *stopped;  // why the task stopped the program
    int state, boxed, answer_boxed, cancelled, abandoned;
    struct task *next;    // in the queue
} task;

typedef struct { task *held; } handle;
#define TASK_OF(v) (PTR(handle, v)->held)

// Generated by the compiler: calls a Trellis function of no arguments.
__attribute__((weak)) value trellis_task_call(value body) { return body; }

static void share_split(list *l, int boxed) {
    if (l->height > 1 || l->size <= CHUNK) return;
    list *whole = new_leaf(l->size, boxed);
    memcpy(whole->places, items_of(l), (size_t)(l->size * width(boxed)) * sizeof(value));
    split_large(l, boxed);
    l->whole = whole;
}

// An object reachable from a value about to cross to another thread is marked.
// Everything reachable from a marked object is marked already.
static void share(value v) {
    static _Thread_local value *found;
    static _Thread_local size_t length, capacity;
#define VISIT(x) do { \
        value child = (x); \
        if (!child || COUNT(HEADER(child)) <= 0) break; \
        HEADER(child)->count = -2 - HEADER(child)->count; \
        if (length == capacity) { \
            capacity = capacity ? capacity * 2 : 256; \
            found = realloc(found, capacity * sizeof(value)); \
            if (!found) trellis_stop("out of memory"); \
        } \
        found[length++] = child; \
    } while (0)
    VISIT(v);
    while (length) {
        value next = found[--length];
        header *h = HEADER(next);
        if (KIND(h) == BLOCK) {
            value *words = PTR(value, next);
            for (uint64_t mask = BOXED(h); mask; mask &= mask - 1) VISIT(words[__builtin_ctzll(mask)]);
        } else if (KIND(h) == LIST) {
            list *l = PTR(list, next);
            share_split(l, (int)BOXED(h));   // no thread may change a shared list
            if (l->height > 1) {
                VISIT(VAL(l->left));
                VISIT(VAL(l->right));
            } else if (BOXED(h) == 1) {
                for (value i = 0; i < l->size; i++) VISIT(items_of(l)[i]);
            }
        } else if (KIND(h) == MAP) {
            map *m = PTR(map, next);
            settle_map(m);   // no thread may change a shared map
            VISIT(VAL(m->left));
            VISIT(VAL(m->right));
            if (BOXED(h) & 1) VISIT(m->key);
            if (BOXED(h) & 2) VISIT(m->item);
        } else if (BOXED(h) == FIBER_MARK) {
            trellis_stop("a paused block cannot pass between tasks");
        }
    }
#undef VISIT
}

// A constant's value and everything in it are never released, so their holders
// are not counted.
static void keep_forever(value v) {
    static _Thread_local value *found;
    static _Thread_local size_t length, capacity;
#define VISIT(x) do { \
        value child = (x); \
        if (!child || COUNT(HEADER(child)) == IMMORTAL) break; \
        HEADER(child)->count = IMMORTAL; \
        live--; \
        if (length == capacity) { \
            capacity = capacity ? capacity * 2 : 256; \
            found = realloc(found, capacity * sizeof(value)); \
            if (!found) trellis_stop("out of memory"); \
        } \
        found[length++] = child; \
    } while (0)
    VISIT(v);
    while (length) {
        value next = found[--length];
        header *h = HEADER(next);
        if (KIND(h) == BLOCK) {
            value *words = PTR(value, next);
            for (uint64_t mask = BOXED(h); mask; mask &= mask - 1) VISIT(words[__builtin_ctzll(mask)]);
        } else if (KIND(h) == LIST) {
            list *l = PTR(list, next);
            if (l->height > 1) {
                VISIT(VAL(l->left));
                VISIT(VAL(l->right));
                if (l->whole) VISIT(VAL(l->whole));
            } else if (BOXED(h) == 1) {
                for (value i = 0; i < l->size; i++) VISIT(items_of(l)[i]);
            }
        } else if (KIND(h) == MAP) {
            map *m = PTR(map, next);
            if (TABLE(m)) {
                for (value i = 0; i < m->key; i++) {
                    if (!SLOTS(m)[i].hash) continue;
                    if (BOXED(h) & 1) VISIT(SLOTS(m)[i].key);
                    if (BOXED(h) & 2) VISIT(SLOTS(m)[i].item);
                }
            } else {
                VISIT(VAL(m->left));
                VISIT(VAL(m->right));
                if (BOXED(h) & 1) VISIT(m->key);
                if (BOXED(h) & 2) VISIT(m->item);
            }
        }
    }
#undef VISIT
}

#ifndef __wasm__
static pthread_mutex_t constants_lock = PTHREAD_MUTEX_INITIALIZER;
#define LOCK_CONSTANTS() pthread_mutex_lock(&constants_lock)
#define UNLOCK_CONSTANTS() pthread_mutex_unlock(&constants_lock)
#else
#define LOCK_CONSTANTS()
#define UNLOCK_CONSTANTS()
#endif

// The first use of a constant hands over what it has just worked out, to be
// kept in `slot`: the value, then whether there is one. `threaded` says the
// program has tasks, which must find nothing in it that reading would change.
value trellis_constant(value *slot, value made, value is_object, value threaded) {
    LOCK_CONSTANTS();
    if (slot[1]) {   // another thread was first
        UNLOCK_CONSTANTS();
        if (is_object) trellis_drop(made);
        return slot[0];
    }
    if (is_object) {
        if (threaded) share(made);
        keep_forever(made);
    }
    slot[0] = made;
    __atomic_store_n(&slot[1], 1, __ATOMIC_RELEASE);
    UNLOCK_CONSTANTS();
    return made;
}

#ifndef __wasm__
// ---- running out of stack
//
// Going past the end of a stack, whether a thread's or a paused block's, faults
// on the page that guards it. The handler needs a stack of its own, one for
// each thread. A fault away from the stack pointer is some other mistake, and
// is left to crash as it would have.
static _Thread_local char signal_stack[1 << 16];

static void faulted(int number, siginfo_t *info, void *context_) {
#if defined(__x86_64__) || defined(__aarch64__)
    ucontext_t *interrupted = context_;
#ifdef __x86_64__
    uintptr_t stack = (uintptr_t)interrupted->uc_mcontext.gregs[REG_RSP];
#else
    uintptr_t stack = (uintptr_t)interrupted->uc_mcontext.sp;
#endif
    uintptr_t at = (uintptr_t)info->si_addr;
    if (at + sizeof signal_stack > stack && at < stack + sizeof signal_stack)
        trellis_stop("recursion went too deep");
#endif
    signal(number, SIG_DFL);   // the instruction runs again and crashes
}

// For each thread that runs Trellis code.
static void watch_stack(void) {
    stack_t room = { .ss_sp = signal_stack, .ss_size = sizeof signal_stack };
    sigaltstack(&room, NULL);
    struct sigaction action = { .sa_sigaction = faulted, .sa_flags = SA_SIGINFO | SA_ONSTACK };
    sigaction(SIGSEGV, &action, NULL);
}

#define MAX_THREADS 63
#define THREAD_STACK ((size_t)1 << 28)

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t queued = PTHREAD_COND_INITIALIZER;    // there is a task to take
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;   // a task's state is new
static task *first_queued, *last_queued;
static value task_count;
static int threads = -1;                  // how many take tasks; -1 before the first spawn
static int busy;                          // how many of them have one
static int stopped_count;                 // how many of those stopped in it
static long queued_count;
static _Thread_local task *own_task;      // the one this thread is running
static int64_t *lives[MAX_THREADS];       // each thread's `live`
static int lives_count;

static void unqueue(task *t) {
    task *before = NULL;
    for (task *at = first_queued; at; before = at, at = at->next) {
        if (at != t) continue;
        if (before) before->next = t->next; else first_queued = t->next;
        if (last_queued == t) last_queued = before;
        queued_count--;
        return;
    }
}

static void discard(task *t) {
    if (t->boxed) trellis_drop(t->result);
    trellis_drop(t->thunk);
    free(t);
}

static void *work(void *unused) {
    (void)unused;
    watch_stack();
    pthread_mutex_lock(&lock);
    lives[lives_count++] = &live;
    for (;;) {
        while (!first_queued) pthread_cond_wait(&queued, &lock);
        task *t = first_queued;
        unqueue(t);
        t->state = RUNNING;
        busy++;
        pthread_mutex_unlock(&lock);

        own_task = t;
        this_task = t->id;
        trellis_dup(t->thunk);
        value result = trellis_task_call(t->thunk);
        if (trellis_unwinding) {
            trellis_unwinding = 0;           // it was cancelled, and has no result
            result = 0;
        } else if (t->boxed) {
            share(result);
        }
        trellis_drop(t->thunk);
        t->thunk = 0;
        this_task = 0;
        own_task = NULL;

        pthread_mutex_lock(&lock);
        t->result = result;
        t->state = DONE;
        if (t->abandoned) {
            pthread_mutex_unlock(&lock);
            discard(t);
            pthread_mutex_lock(&lock);
        }
        busy--;
        pthread_cond_broadcast(&changed);
    }
    return NULL;
}

static int add_thread(void) {
    pthread_attr_t attributes;
    pthread_t thread;
    pthread_attr_init(&attributes);
    pthread_attr_setstacksize(&attributes, THREAD_STACK);
    pthread_attr_setdetachstate(&attributes, PTHREAD_CREATE_DETACHED);
    int failed = pthread_create(&thread, &attributes, work, NULL);
    pthread_attr_destroy(&attributes);
    if (!failed) threads++;
    return !failed;
}

// TRELLIS_THREADS sets how many threads take tasks; by default one for each core
// beside the program's own.
static void start_threads(void) {
    const char *wanted = getenv("TRELLIS_THREADS");
    long count = wanted ? atol(wanted) : sysconf(_SC_NPROCESSORS_ONLN) - 1;
    if (count > MAX_THREADS) count = MAX_THREADS;
    threads = 0;
    while (threads < count && add_thread()) {}
}

static void park(const char *message) {
    task *t = own_task;
    pthread_mutex_lock(&lock);
    t->stopped = message;
    t->state = STOPPED;
    stopped_count++;
    pthread_cond_broadcast(&changed);
    for (;;) pthread_cond_wait(&queued, &lock);
}

static void cancel(task *t) {
    pthread_mutex_lock(&lock);
    t->cancelled = 1;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
}

// The last holder of the handle has let go.
static void release_task(value v) {
    task *t = TASK_OF(v);
    pthread_mutex_lock(&lock);
    t->cancelled = 1;
    if (t->state == QUEUED) unqueue(t);
    int over = t->state == QUEUED || t->state == INLINE || t->state == DONE;
    // a thread that stopped is still in the task's code, so its memory stays
    if (!over) t->abandoned = 1;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
    if (over) discard(t);
}

// Before looking at what is left: cancelled tasks may still be running.
static void settle(void) {
    pthread_mutex_lock(&lock);
    while (first_queued || busy > stopped_count) pthread_cond_wait(&changed, &lock);
    pthread_mutex_unlock(&lock);
}

// Wait for the next thing the task asks for. Empty when it has ended, or has
// not started.
value trellis_task_next(value of) {
    task *t = TASK_OF(of);
    pthread_mutex_lock(&lock);
    while (t->state == RUNNING || t->state == SERVING) pthread_cond_wait(&changed, &lock);
    if (t->state == STOPPED) {
        pthread_mutex_unlock(&lock);
        trellis_stop(t->stopped);
    }
    value request = 0;
    if (t->state == ASKING) {
        request = t->request;
        t->request = 0;
        t->state = SERVING;
    }
    pthread_mutex_unlock(&lock);
    if (!request) return 0;
    value requests = trellis_list_push(0, request, 1);
    trellis_drop(request);
    return requests;
}

// The first task in the list that has something to say: it has ended, or else
// it asks for something. With no thread for any of them, the first one, which
// then runs where it is awaited.
value trellis_task_first(value tasks) {
    value count = trellis_list_length(tasks);
    if (!count) trellis_stop("race of no tasks");
    pthread_mutex_lock(&lock);
    for (;;) {
        value ended = -1, asking = -1, waiting = -1;
        int running = 0;
        for (value i = 0; i < count; i++) {
            task *t = TASK_OF(borrowed_item(PTR(list, tasks), i));
            if ((t->state == DONE || t->state == STOPPED) && ended < 0) ended = i;
            if (t->state == ASKING && asking < 0) asking = i;
            if (t->state == QUEUED && waiting < 0) waiting = i;
            if (t->state == RUNNING) running = 1;
        }
        value found = ended >= 0 ? ended : asking;
        if (found < 0 && waiting >= 0) {
            // they should all run at once, so take on more threads if need be
            if (threads > 0 || (threads == 0 && !getenv("TRELLIS_THREADS"))) {
                while (threads - busy < queued_count && threads < MAX_THREADS && add_thread()) {
                    pthread_cond_signal(&queued);
                }
            }
            if (!running && threads <= busy) found = waiting;
        }
        if (found >= 0) {
            pthread_mutex_unlock(&lock);
            return found;
        }
        pthread_cond_wait(&changed, &lock);
    }
}

value trellis_task_answer(value raw, value answer, value boxed) {
    task *t = PTR(task, raw);
    if (boxed) share(answer);
    pthread_mutex_lock(&lock);
    t->answer = answer;
    t->answer_boxed = (int)boxed;
    t->state = RUNNING;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
    return 0;
}

// From a task's own thread: have whoever awaits it call `request`.
value trellis_task_ask(value request) {
    task *t = own_task;
    share(request);
    pthread_mutex_lock(&lock);
    value unsent = t->cancelled ? request : 0;
    if (!unsent) {
        t->request = request;
        t->state = ASKING;
        pthread_cond_broadcast(&changed);
        while (t->state != RUNNING && !t->cancelled) pthread_cond_wait(&changed, &lock);
    }
    int cancelled = t->cancelled;
    value answer = t->answer, unserved = cancelled ? t->request : 0;
    if (cancelled) {
        t->request = 0;
        t->state = RUNNING;
    }
    t->answer = 0;
    int boxed = t->answer_boxed;
    t->answer_boxed = 0;
    pthread_mutex_unlock(&lock);
    if (cancelled) {
        trellis_drop(unsent);
        trellis_drop(unserved);
        if (boxed) trellis_drop(answer);
        trellis_unwinding = CANCELLED;
        return 0;
    }
    return answer;
}

// no thread has taken it, so the caller runs it
static int claim(task *t) {
    pthread_mutex_lock(&lock);
    int mine = t->state == QUEUED;
    if (mine) {
        unqueue(t);
        t->state = INLINE;
    }
    pthread_mutex_unlock(&lock);
    return mine;
}

static void enqueue(task *t) {
    share(t->thunk);
    pthread_mutex_lock(&lock);
    if (threads < 0) start_threads();
    t->id = ++task_count;
    if (last_queued) last_queued->next = t; else first_queued = t;
    last_queued = t;
    queued_count++;
    pthread_cond_signal(&queued);
    pthread_mutex_unlock(&lock);
}
#else
// One thread: every task runs where it is awaited, and nothing is ever asked.
static void park(const char *message) { (void)message; }
static void cancel(task *t) { t->cancelled = 1; }
static void release_task(value v) {
    task *t = TASK_OF(v);
    if (t->boxed) trellis_drop(t->result);
    trellis_drop(t->thunk);
    free(t);
}
value trellis_task_next(value of) { (void)of; return 0; }
value trellis_task_first(value tasks) {
    if (!trellis_list_length(tasks)) trellis_stop("race of no tasks");
    return 0;
}
value trellis_task_answer(value raw, value answer, value boxed) { (void)raw; (void)answer; (void)boxed; return 0; }
value trellis_task_ask(value request) { return request; }
static int claim(task *t) {
    int mine = t->state == QUEUED;
    if (mine) t->state = INLINE;
    return mine;
}
static void enqueue(task *t) { (void)t; }
#endif

// Takes its own reference to the thunk. `boxed` says whether the result is an object.
value trellis_task_spawn(value thunk, value boxed) {
    task *t = calloc(1, sizeof(task));
    if (!t) trellis_stop("out of memory");
    handle *h = allocate(sizeof(handle), STRING, TASK_MARK);
    h->held = t;
    trellis_dup(thunk);
    t->thunk = thunk;
    t->boxed = (int)boxed;
    enqueue(t);
    return VAL(h);
}

// nanoseconds on a clock that only goes forwards
value trellis_ticks(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (value)now.tv_sec * 1000000000 + now.tv_nsec;
}

// how many threads can work at once, counting the program's own
value trellis_cores(void) {
#ifdef MAX_THREADS
    static _Thread_local long found;
    if (!found) {
        const char *wanted = getenv("TRELLIS_THREADS");
        found = wanted ? atol(wanted) + 1 : sysconf(_SC_NPROCESSORS_ONLN);
        if (found < 1) found = 1;
        if (found > MAX_THREADS) found = MAX_THREADS;
    }
    return found;
#else
    return 1;
#endif
}

value trellis_task_claim(value of) {
    task *t = TASK_OF(of);
    return claim(t) ? trellis_list_push(0, t->thunk, 1) : 0;
}

value trellis_task_result(value of) {
    task *t = TASK_OF(of);
    if (t->boxed) trellis_dup(t->result);
    return t->result;
}

value trellis_task_cancel(value raw) {
    cancel(PTR(task, raw));
    return 0;
}

value trellis_task_none(void) { trellis_stop("race of no tasks"); }

// what `Concurrent.winner` gives when the program has no handler of its own
value trellis_concurrent_winner(value count) { (void)count; return -1; }

// ---- tasks and handlers
//
// A handler notes which task installed it, so an operation performed by another
// is sent back to that one. External handlers have no note: they are the
// program's own.

value trellis_task_own(value token) {
    *PTR(value, token) = this_task;
    return 0;
}

value trellis_task_owns(value token) { return (token ? *PTR(value, token) : 0) == this_task; }

value trellis_task_current(void) {
#ifndef __wasm__
    return VAL(own_task);
#else
    return 0;
#endif
}

// Generated by the compiler: calls Trellis's main.
void trellis_entry(void);

static int64_t left;   // the objects the program's thread had not released

static void *run(void *unused) {
    (void)unused;
#ifndef __wasm__
    watch_stack();
#endif
    trellis_entry();
    if (trellis_unwinding) trellis_stop("a final operation had no handler left");
    left = live;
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
    if (pthread_create(&thread, &attributes, run, NULL)) trellis_stop("cannot start the program");
    pthread_join(thread, NULL);
#endif
    // For testing: has everything the program made been released?
#ifndef __wasm__
    if (getenv("TRELLIS_CHECK_MEMORY")) {
        settle();
        for (int i = 0; i < lives_count; i++) left += *lives[i];
    }
#endif
    if (left && getenv("TRELLIS_CHECK_MEMORY")) {
        fflush(stdout);
        fprintf(stderr, "leaked %lld objects\n", (long long)left);
    }
    return 0;
}
