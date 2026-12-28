// The runtime for programs built by the bootstrap compiler. Every ctrl value is
// one 64-bit word: an integer, the bits of a double, or a pointer. Nothing is
// ever freed.
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

static void *allocate(size_t size) {
    static char *next, *end;
    size = (size + 15) & ~(size_t)15;
    if (size > (size_t)(end - next)) {
        size_t chunk = size > (1 << 22) ? size : (1 << 22);
        next = malloc(chunk);
        if (!next) ctrl_stop("out of memory");
        end = next + chunk;
    }
    void *result = next;
    next += size;
    return result;
}

value ctrl_alloc(value bytes) { return VAL(allocate((size_t)bytes)); }

// ---- strings

typedef struct { value length; char bytes[]; } string;

static value new_string(const char *bytes, value length) {
    string *s = allocate(sizeof(string) + (size_t)length + 1);
    s->length = length;
    if (length) memcpy(s->bytes, bytes, (size_t)length);
    s->bytes[length] = 0;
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
    string *s = allocate(sizeof(string) + (size_t)(x->length + y->length) + 1);
    s->length = x->length + y->length;
    memcpy(s->bytes, x->bytes, (size_t)x->length);
    memcpy(s->bytes + x->length, y->bytes, (size_t)y->length);
    s->bytes[s->length] = 0;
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

typedef struct list {
    struct list *left, *right;
    value size, height, item;
} list;

static value size_of(list *l) { return l ? l->size : 0; }
static value height_of(list *l) { return l ? l->height : 0; }

static list *node(list *left, value item, list *right) {
    list *n = allocate(sizeof(list));
    n->left = left;
    n->right = right;
    n->item = item;
    n->size = size_of(left) + size_of(right) + 1;
    value a = height_of(left), b = height_of(right);
    n->height = (a > b ? a : b) + 1;
    return n;
}

// For two sides whose heights differ by at most two.
static list *balance(list *left, value item, list *right) {
    value a = height_of(left), b = height_of(right);
    if (a > b + 1) {
        if (height_of(left->left) >= height_of(left->right))
            return node(left->left, left->item, node(left->right, item, right));
        list *middle = left->right;
        return node(node(left->left, left->item, middle->left), middle->item,
                    node(middle->right, item, right));
    }
    if (b > a + 1) {
        if (height_of(right->right) >= height_of(right->left))
            return node(node(left, item, right->left), right->item, right->right);
        list *middle = right->left;
        return node(node(left, item, middle->left), middle->item,
                    node(middle->right, right->item, right->right));
    }
    return node(left, item, right);
}

static list *join_lists(list *left, value item, list *right) {
    if (height_of(left) > height_of(right) + 1)
        return balance(left->left, left->item, join_lists(left->right, item, right));
    if (height_of(right) > height_of(left) + 1)
        return balance(join_lists(left, item, right->left), right->item, right->right);
    return node(left, item, right);
}

static list *without_first(list *l) {
    if (!l->left) return l->right;
    return balance(without_first(l->left), l->item, l->right);
}

value ctrl_list_length(value l) { return size_of(PTR(list, l)); }

value ctrl_list_get(value l, value index) {
    list *n = PTR(list, l);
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

static list *replaced(list *n, value index, value item) {
    value before = size_of(n->left);
    if (index < before) return node(replaced(n->left, index, item), n->item, n->right);
    if (index > before) return node(n->left, n->item, replaced(n->right, index - before - 1, item));
    return node(n->left, item, n->right);
}

value ctrl_list_set(value l, value index, value item) {
    if (index < 0 || index >= size_of(PTR(list, l))) ctrl_stop("list index out of range");
    return VAL(replaced(PTR(list, l), index, item));
}

value ctrl_list_append(value l, value item) { return VAL(join_lists(PTR(list, l), item, NULL)); }

value ctrl_list_concat(value a, value b) {
    if (!a) return b;
    if (!b) return a;
    value first = ctrl_list_get(b, 0);
    return VAL(join_lists(PTR(list, a), first, without_first(PTR(list, b))));
}

value ctrl_list_tail(value l) { return VAL(without_first(PTR(list, l))); }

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
        if (__builtin_add_overflow(total, ctrl_list_get(l, i), &total)) ctrl_overflow();
    return total;
}

value ctrl_list_sum_number(value l) {
    double total = 0;
    value length = ctrl_list_length(l), bits;
    for (value i = 0; i < length; i++) total += as_double(ctrl_list_get(l, i));
    memcpy(&bits, &total, sizeof bits);
    return bits;
}

value ctrl_string_join(value l, value separator) {
    value count = ctrl_list_length(l), total = 0;
    string *between = PTR(string, separator);
    for (value i = 0; i < count; i++)
        total += PTR(string, ctrl_list_get(l, i))->length + (i ? between->length : 0);
    string *result = allocate(sizeof(string) + (size_t)total + 1);
    result->length = total;
    char *at = result->bytes;
    for (value i = 0; i < count; i++) {
        string *part = PTR(string, ctrl_list_get(l, i));
        if (i) {
            memcpy(at, between->bytes, (size_t)between->length);
            at += between->length;
        }
        memcpy(at, part->bytes, (size_t)part->length);
        at += part->length;
    }
    *at = 0;
    return VAL(result);
}

// ---- maps: balanced trees ordered by key. kind: 0 integer keys, 2 string keys

typedef struct map {
    struct map *left, *right;
    value height, key, item;
} map;

static value depth_of(map *m) { return m ? m->height : 0; }

static map *branch(map *left, value key, value item, map *right) {
    map *m = allocate(sizeof(map));
    m->left = left;
    m->right = right;
    m->key = key;
    m->item = item;
    value a = depth_of(left), b = depth_of(right);
    m->height = (a > b ? a : b) + 1;
    return m;
}

static map *rebalance(map *left, value key, value item, map *right) {
    value a = depth_of(left), b = depth_of(right);
    if (a > b + 1) {
        if (depth_of(left->left) >= depth_of(left->right))
            return branch(left->left, left->key, left->item, branch(left->right, key, item, right));
        map *mid = left->right;
        return branch(branch(left->left, left->key, left->item, mid->left), mid->key, mid->item,
                      branch(mid->right, key, item, right));
    }
    if (b > a + 1) {
        if (depth_of(right->right) >= depth_of(right->left))
            return branch(branch(left, key, item, right->left), right->key, right->item, right->right);
        map *mid = right->left;
        return branch(branch(left, key, item, mid->left), mid->key, mid->item,
                      branch(mid->right, right->key, right->item, right->right));
    }
    return branch(left, key, item, right);
}

static int order(value a, value b, value kind) {
    if (kind == 2) return compare_strings(a, b);
    return (a > b) - (a < b);
}

static map *inserted(map *m, value key, value item, value kind) {
    if (!m) return branch(NULL, key, item, NULL);
    int side = order(key, m->key, kind);
    if (side < 0) return rebalance(inserted(m->left, key, item, kind), m->key, m->item, m->right);
    if (side > 0) return rebalance(m->left, m->key, m->item, inserted(m->right, key, item, kind));
    return branch(m->left, key, item, m->right);
}

static map *without_smallest(map *m) {
    if (!m->left) return m->right;
    return rebalance(without_smallest(m->left), m->key, m->item, m->right);
}

static map *removed(map *m, value key, value kind) {
    if (!m) return NULL;
    int side = order(key, m->key, kind);
    if (side < 0) return rebalance(removed(m->left, key, kind), m->key, m->item, m->right);
    if (side > 0) return rebalance(m->left, m->key, m->item, removed(m->right, key, kind));
    if (!m->left) return m->right;
    if (!m->right) return m->left;
    map *next = m->right;
    while (next->left) next = next->left;
    return rebalance(m->left, next->key, next->item, without_smallest(m->right));
}

static value none_cell[1] = {0};

static value some(value item) {
    value *cell = allocate(2 * sizeof(value));
    cell[0] = 1;
    cell[1] = item;
    return VAL(cell);
}

value ctrl_map_get(value m, value key, value kind) {
    map *n = PTR(map, m);
    while (n) {
        int side = order(key, n->key, kind);
        if (!side) return some(n->item);
        n = side < 0 ? n->left : n->right;
    }
    return VAL(none_cell);
}

value ctrl_map_set(value m, value key, value item, value kind) {
    return VAL(inserted(PTR(map, m), key, item, kind));
}

value ctrl_map_remove(value m, value key, value kind) { return VAL(removed(PTR(map, m), key, kind)); }

static value keys_into(map *m, value result) {
    if (!m) return result;
    result = keys_into(m->left, result);
    result = ctrl_list_append(result, m->key);
    return keys_into(m->right, result);
}

value ctrl_map_keys(value m) { return keys_into(PTR(map, m), 0); }

// ---- the outside world

static int argument_count;
static char **argument_values;

value ctrl_files_read(value path) {
    FILE *file = fopen(PTR(string, path)->bytes, "rb");
    if (!file) return VAL(none_cell);
    size_t length = 0, capacity = 4096, got;
    char *bytes = malloc(capacity);
    while (bytes && (got = fread(bytes + length, 1, capacity - length, file)) > 0) {
        length += got;
        if (length == capacity) bytes = realloc(bytes, capacity *= 2);
    }
    if (!bytes) ctrl_stop("out of memory");
    int failed = ferror(file);
    fclose(file);
    value result = failed ? VAL(none_cell) : some(new_string(bytes, (value)length));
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
    value result = 0;
    for (int i = 1; i < argument_count; i++)
        result = ctrl_list_append(result, new_string(argument_values[i], (value)strlen(argument_values[i])));
    return result;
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
    // Walking a deep structure recurses deeply, so give the program a large stack.
    pthread_attr_t attributes;
    pthread_t thread;
    pthread_attr_init(&attributes);
    pthread_attr_setstacksize(&attributes, (size_t)1 << 29);
    if (pthread_create(&thread, &attributes, run, NULL)) ctrl_stop("cannot start the program");
    pthread_join(thread, NULL);
    return 0;
}
