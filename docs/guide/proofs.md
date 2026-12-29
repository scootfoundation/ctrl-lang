# Proofs

`trellisc lean` writes a program's code, and claims about it, in [Lean](https://lean-lang.org), so that the claims can be proved. A claim is a function that returns `boolean`.

This is new, and works for a small part of the language. It is a tool beside the compiler: a build does not need Lean.

```
./trellis --build
build/trellisc lean library <folder holding main.trl> Model.lean <claim>...
```

A claim is written `module.name`, and states that the function never returns `false`, or that it always returns `true`, for every input. `module.name:module.start:module.step` states the same of every state a machine reaches from `start` by calling `step`. The file imports `verify/lean/Trellis.lean`, and is checked with the Lean version in `verify/lean/lean-toolchain`. `python3 tools/check_translation.py` runs programs compiled and in Lean, and compares what they print.

## What can be translated

`integer` and ranges such as `Integer<0, 100>`, `boolean`, `string`, lists, `Option`, records, unions, functions as values, `match`, `if`, `return`, `is`, and `map`, `filter`, `fold`, `all`, `sum` and `contains`.

Not yet translated: effects and `try`, `mutable`, `number`, maps, tasks, `decode` and `encode`, the length or bytes of a `string`, a `where` type in a claim's inputs, and `return` inside a `match` that gives a value.
