# What is missing

The compiler accepts a [subset](https://github.com/scootfoundation/ctrl-lang/blob/main/docs/grammar.md) of the [reference](https://github.com/scootfoundation/ctrl-lang/blob/main/docs/reference.md).

## Not built yet

- `Pointer` and `Reference`
- Timers, channels and `race`, and tasks that wait for input or output at the same time. See [Tasks](concurrency.md).
- `trusted` and `onRelease`
- `decode` and `encode` of unions, maps and `Option`
- `check` and model modules, and native code

## Differences from the reference

- The rules for `once` values are stricter than they need to be: reading one field of a record that holds one uses the whole record, and a function written inside cannot capture one even if it runs once itself.
- A constant for a `where` type is not checked when compiling: use `is`.
- `is` narrows a name that cannot change, and only when it is the whole condition of an `if`.
- Bounds are only worked out from `+`, `-`, `*`, constants and other bounded values.
- A kept `resume` in a `query` or `mutation` clause can still be dropped without being called.
- A clause for an operation with type parameters has to end by resuming, unless the operation is `final`. A `pause` or `external` operation takes none.
- An effect with type parameters appears once in a `uses` list, so one function cannot use `State<integer>` and `State<string>` together. Nested `try`s can each have their own.

## Limits of the compiler

- Only tried on x86-64 Linux.
- A paused block has 8 MB of stack, and going past it crashes the program.
- A `List` of pure functions cannot be passed where a list of functions that use an effect is wanted.
- A reference cycle is never freed.
- A task that only computes cannot be stopped: a scope that cancels it still waits for it.
- A task cannot give back, or pass to a handler outside it, a paused block.
