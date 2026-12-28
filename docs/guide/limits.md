# What is missing

[Home](index.html)

The compiler accepts a [subset](https://github.com/scootfoundation/ctrl-lang/blob/main/docs/grammar.md) of the [reference](https://github.com/scootfoundation/ctrl-lang/blob/main/docs/reference.md).

## Not built yet

- Type parameters on effects and operations, and `Pointer` and `Reference`
- Bounded integers, variadic functions and string templates
- A lambda parameter without parentheses, as in `x => x`
- `where`, `is`, `decode`, `trusted` and `onRelease`
- `check` and model modules, and native code

## Differences from the reference

- `once` is accepted but not checked when compiling. Resuming twice stops the program instead.
- A kept `resume` in a `query` or `mutation` clause can still be dropped without being called.

## Limits of the compiler

- Only tried on x86-64 Linux.
- A paused block has 8 MB of stack, and going past it crashes the program.
- A `List` of pure functions cannot be passed where a list of functions that use an effect is wanted.
- A reference cycle is never freed.
