# The bootstrap compiler

A compiler from the [subset](grammar.md) to LLVM IR, written in Python. It is to be deleted once the compiler written in ctrl can build itself.

```
./ctrl <folder holding main.ctrl> <program>     # needs Python 3 and clang
python3 tools/run_tests.py                      # every program under tests/features/
```

| File | Does |
| --- | --- |
| `bootstrap/lexer.py`, `parser.py`, `syntax.py` | source to syntax tree |
| `bootstrap/modules.py` | finds modules and orders them by their imports |
| `bootstrap/declarations.py` | module-level names and written types |
| `bootstrap/typesys.py` | types, effect sets, unification |
| `bootstrap/check.py`, `exhaust.py` | types, `uses`, clauses, exhaustiveness |
| `bootstrap/lower.py` | LLVM IR |
| `runtime/ctrl_runtime.c` | strings, lists, maps, files, stopping |
| `library/` | `map`, `filter`, `fold` and `all` in ctrl, and the external effects |

## The compiler in ctrl

`compiler/` holds the compiler that will replace the Python one. It is written one stage at a time, and each stage is compared with the Python stage. So far it has the lexer and parser.

```
python3 tools/compare_stages.py     # parses every .ctrl file, and damaged copies, with both
```

[Where ctrl made this awkward](findings.md).

## How effects are compiled

A function type's effects come in two kinds, and they are passed differently.

- An effect **written by name**, as in `() => A uses Fail`, is an extra argument. Whoever calls the function passes the handler.
- An effect from a **type parameter**, as in `T => T uses E`, is not passed. The function value captured its handler where it was made.

This is what makes a callback go to the handler around the place it was written, and not to one inside the function that runs it. Where a value of one shape is used as the other, the compiler wraps it.

A handler is a block of one function per operation. A tail-resuming clause is an ordinary call. A `final` operation runs its clause, sets a flag holding the result, and each caller returns until the `try` that owns the handler takes it.

## Limits

- A function value is only adapted at the top. A `List` of pure functions cannot be passed where a list of functions that use `Ask` is wanted.
- A `final` operation performed after its `try` has ended, through a function value that escaped it, stops the program.
- Nothing is freed.
- A list is a balanced tree, so reading by position takes logarithmic time.
