# The compiler

A compiler from the [subset](grammar.md) to LLVM IR, written in ctrl.

```
./ctrl <folder holding main.ctrl> <program>     # needs only clang
python3 tools/run_tests.py                      # every program under tests/features/
```

| Module in `compiler/` | What it does |
| --- | --- |
| `lexer`, `parser`, `syntax` | Source text to a syntax tree |
| `load` | Finds the modules of a program and orders them |
| `world` | Module-level names, types and effects |
| `types`, `check`, `exhaust` | Types, effects and coverage of `match`, giving a `typed` tree |
| `lower` | The typed tree to LLVM IR |

`runtime/ctrl_runtime.c` has strings, lists, maps, files and stopping. `library/` has `map`, `filter`, `fold` and `all` in ctrl, and the external effects.

The type variables are an effect, `Types`, with one handler around both checking and code generation, so no pass is needed to write the solved types back into the tree. A number literal such as `1.5` is turned into bits by the runtime (`ctrl_number_literal`), because ctrl has no operation that gives the bits of a double. A compile error is printed on standard output, because ctrl has no operation for standard error; `./ctrl` moves it to standard error.

[Where ctrl made this awkward](findings.md).

## Building from the seed

`seed/ctrlc.ll` is the compiler as LLVM IR. `./ctrl` links it with the runtime, uses it to compile `compiler/`, and keeps the result as `build/ctrlc`.

The seed may be older than the sources. It only has to be able to compile them, and the runtime has to keep the functions it calls. So a new language feature takes two steps:

1. Teach the compiler the feature without using it in `compiler/`.
2. Run `tools/update_seed.sh`. The compiler may use the feature from then on.

`tools/update_seed.sh` saves a new seed only if the compiler rebuilds itself identically, and `tools/run_tests.py` checks the same.

A first Python compiler built the first seed. It is in the git history, up to [PR 5](https://github.com/scootfoundation/ctrl-lang/pull/5). Compiling its own source (about 7,000 lines) took 0.6 seconds and 584 MB of memory on the development machine, which was x86-64 Linux. The seed has not been tried on another system.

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
