# What is missing

The compiler accepts a [subset](https://github.com/scootfoundation/trellis-lang/blob/main/docs/grammar.md) of the [reference](https://github.com/scootfoundation/trellis-lang/blob/main/docs/reference.md).

## Not built yet

- `Reference`, and the `native/memory` module
- Timers and channels, and tasks that wait for input or output at the same time. See [Tasks](concurrency.md).
- Fetching libraries. A [library](modules.md#libraries) is a folder you already have, named by its path.
- `onRelease`
- [Html blocks](basics.md#html-blocks) have no comments, no names with a hyphen such as `aria-label`, and no element without a tag to group several. `html` is the only tag a block can have.
- `decode` and `encode` of unions, maps and `Option`
- `check` and model modules. [Proofs](proofs.md) covers claims about functions, and only a part of the language can be translated for them.
- [Native code](native.md) takes and gives only numbers, booleans, strings and pointers, and a web page cannot have any

## Differences from the reference

- The rules for `once` values are stricter than they need to be: reading one field of a record that holds one uses the whole record, and a function written inside cannot capture one even if it runs once itself.
- A `query` or `mutation` clause that passes `resume` to a function counts as keeping it, even if the function ignores it. So does reading any field of a record that holds it, another field included.
- A constant for a `where` type is not checked when compiling: use `is`.
- `is` narrows a name that cannot change, and only when it is the whole condition of an `if`.
- Bounds are only worked out from `+`, `-`, `*`, constants and other bounded values.
- A kept `resume` in a `query` or `mutation` clause can still be dropped without being called.
- A kept `resume` uses the caller's handlers only for effects its type names, not those from a type parameter. For those it can be called after their `try` has ended. An operation it then asks of that `try` still runs a clause that only ends by calling `resume`. Any other clause needs its `try`, so the operation stops the program, which the compiler does not refuse.
- In a program with a kept `resume`, a call of a function value that is not a tail call holds a little more on the stack, and so does a call of a function that may end in one. Recursion through such calls goes about a quarter less deep, also away from the paused code, and the calls are slower.
- A clause for an operation with type parameters has to end by resuming, unless the operation is `final`. A `pause` or `external` operation takes none.
- An effect with type parameters appears once in a `uses` list, so one function cannot use `State<integer>` and `State<string>` together. Nested `try`s can each have their own.
- A constant made from a function that is generic in its effects, such as `held = same(open)` where `open<E>` takes a `Task<E>`, needs a type line if it also holds a lambda.

## Limits of the compiler

- Only tried on x86-64 Linux.
- Recursion that is not a tail call uses stack: 512 MB for the program, 256 MB for a task on a thread of its own and 8 MB for a paused block. Going past it stops the program.
- LLVM 18 cannot compile some functions that call themselves and also end in a call of another. `./trellis` builds those with no loop made of their calls of themselves, so the ones not in tail position take stack, even those that would otherwise have become a loop.
- A `List` of pure functions cannot be passed where a list of functions that use an effect is wanted.
- A reference cycle is never freed.
- A task that only computes cannot be stopped. A dropped one keeps its thread until it ends.
- A task cannot give back, or pass to a handler outside it, a paused block.
