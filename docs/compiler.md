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

`compiler/` holds the compiler that will replace the Python one. It does everything the Python one does: the same programs compile to the same LLVM IR, and the same mistakes give the same error on the same line. Build it with the Python stage and run it:

```
./ctrl compiler ctrlc
./ctrlc build library <folder holding main.ctrl> program.ll
clang -O1 program.ll runtime/ctrl_runtime.c -o program -lm -lpthread
```

It prints a compile error on standard output, because ctrl has no operation for standard error.

`python3 tools/compare_stages.py` checks the two against each other on every test program, the compiler's own source and damaged copies of both, and checks that the compiler built by the ctrl compiler produces the same IR for itself again. It does. Compiling its own source (about 7,000 lines) took 0.6 seconds and 584 MB of memory on the development machine. The memory is high because nothing is freed.

| Module | What it does |
| --- | --- |
| `lexer`, `parser`, `syntax`, `dump` | Source text to a syntax tree |
| `load` | Finds the modules of a program and orders them |
| `world` | Module-level names, types and effects |
| `types`, `check`, `exhaust` | Types, effects and coverage of `match`, giving a `typed` tree |
| `lower` | The typed tree to LLVM IR |

The type variables are an effect, `Types`, with one handler around both checking and code generation, so no pass is needed to write the solved types back into the tree.

A number literal such as `1.5` is turned into bits by the runtime (`ctrl_number_literal`), because ctrl has no operation that gives the bits of a double.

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
