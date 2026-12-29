# Proofs

A claim is a function that returns `boolean`. `tools/verify.py` writes the program and its claims in [Lean](https://lean-lang.org), and Lean checks a proof that each claim holds for every input. You write the claim. The proof is written in Lean, by hand or by a language model, and nobody has to read it.

This is new, and works for a small part of the language. It is a tool beside the compiler: a build does not need Lean, and does not check proofs.

## A claim

```typescript
shell module main exports main;

import Process from shell module standard/system;
import discountNeverRaises from pure module price;

main: () => void uses Process
main = () => {
  Process.print(`${discountNeverRaises(80, 25)}\n`);
};
```

```typescript
pure module price exports discountNeverRaises;

type Percent: Integer<0, 100>;

discountNeverRaises: (integer, Percent) => boolean
discountNeverRaises = (price, percent) => price < 0 || discounted(price, percent) <= price;

discounted: (integer, Percent) => integer
discounted = (price, percent) => price - price * percent / 100;
```

```text
true
```

Beside `main.trl`, the file `claims.txt` lists what is to be proved, one claim to a line. A line starting with `#` is a comment.

```
price.discountNeverRaises
```

The claim is about every `integer` and every `Percent`. The proof goes in `Proofs.lean` in the same folder.

```
python3 tools/verify.py <folder> [--build <folder>]
```

`--build` keeps the Lean that is written from the program, in `Model.lean`, which is what a proof is written against. For each claim `module.name` it states two things, and the proof has one of them as `Proof.«module».«name».always` or `.holds`.

| It reports | The proof says |
| --- | --- |
| `proved: always true, and never stops` | the claim returns `true` for every input |
| `proved: never false; it may stop, as on overflow` | no input makes it return `false`. It may stop, or run for ever. |
| `not proved` | there is no proof, or it rests on `sorry` or an axiom of its own |

## Claims about a state machine

Some things are true only of the states a machine can get to. A line `module.name:module.start:module.step` claims that `name` returns `true` for every state reached from `start` by calling `step` any number of times. `name` takes a state, and `step` a state and an event.

```
vault.frozenHasMoney:vault.start:vault.step
```

`verify/examples/vault` has this claim and its proof. `verify/examples/simplify` proves that simplifying an expression keeps its value, and `verify/examples/coverage` proves a property of the compiler's check that a `match` covers every case.

## What a proof is worth

A proof is checked by Lean's kernel, so a wrong step in it is not accepted. It still rests on these:

- **The claim.** A claim that says less than you meant can be proved and tell you little. Read `claims.txt` and the functions it names.
- **The translation.** The proof is about the Lean written from your program. `tools/check_translation.py` runs programs both ways and compares them, which finds mistakes but cannot rule them out.
- **The compiled program.** Nothing is proved about the compiler's LLVM output, the runtime or C code.
- **Room to run.** Running out of stack or memory is not modelled, so "never stops" does not cover it.

## What can be translated

`integer` and ranges such as `Integer<0, 100>`, `boolean`, `string`, lists, `Option`, records, unions, functions as values, `match`, `if`, `return`, `is`, and `map`, `filter`, `fold`, `all`, `sum` and `contains`. Recursion needs no proof that it ends before something is proved about it.

`tools/verify.py` says so when a claim reaches something else. Not yet translated: effects and `try`, `mutable`, `number`, maps, tasks, `decode` and `encode`, the length or bytes of a `string`, a `where` type in a claim's inputs, and `return` inside a `match` that gives a value. There are no generated test inputs yet: a claim is proved or not, and is not first tried on examples.

## Lean

The version in `verify/lean/lean-toolchain` is needed. Install it with [elan](https://github.com/leanprover/elan), or set `LEAN` to the path of its `lean`. `python3 tools/check_translation.py` checks the translation and the example proofs.
