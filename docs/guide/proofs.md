# Proofs

A claim is something a program says is always true, such as a function that returns `true` whatever it is given. `tools/verify.py` writes the program and its claims in [Lean](https://lean-lang.org), and Lean checks a proof that each claim holds for every input. You write the claim. The proof is written in Lean, by hand or by a language model, and nobody has to read it. A function that walks a list by calling itself with the next index is proved by induction over that index; `Trellis.Steps` in `verify/lean/Trellis.lean` has the lemmas for it.

This is new, and works for a small part of the language. It is a tool beside the compiler: a build does not need Lean, and does not check proofs.

## A claim

Claims are written in the module `claims`, in `claims.trl` beside `main.trl`. Every value it exports is a claim. A function that returns `boolean` claims that it returns `true` for every input. Its other functions are helpers.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import discounted from pure module price;

main: () => void uses Process
main = () => {
  Process.print(`${discounted(80, 25)}\n`);
};
```

```typescript
pure module claims exports discountNeverRaises;

import Percent, discounted from pure module price;

discountNeverRaises: (integer, Percent) => boolean
discountNeverRaises = (price, percent) => price < 0 || discounted(price, percent) <= price;
```

```typescript
pure module price exports Percent, discounted;

type Percent: Integer<0, 100>;

discounted: (integer, Percent) => integer
discounted = (price, percent) => price - price * percent / 100;
```

```text
60
```

`claims` is an ordinary module, checked like the others: it imports what it is about, and it is a `state` or `shell` module if it imports one. A claim uses no effects, so one about a function that does handles them in a `try`. The program does not import it, so building the program leaves it out, and it is `tools/verify.py` that checks it. The claim above is about every `integer` and every `Percent`. The proof goes in `Proofs.lean` in the same folder.

```
python3 tools/verify.py <folder> [--build <folder>]
```

`--build` keeps the Lean that is written from the program, in `Model.lean`, which is what a proof is written against. For each claim it states two things, and the proof has one of them as `Proof.«claims».«name».always` or `.holds`.

| It reports | The proof says |
| --- | --- |
| `proved: always true, and never stops` | the claim returns `true` for every input |
| `proved: never false; it may stop, as on overflow` | no input makes it return `false`. It may stop, or run for ever. |
| `not proved` | there is no proof, or it rests on `sorry` or an axiom of its own |

## Claims about a state machine

Some things are true only of the states a machine can get to. `EveryState(start, step, holds)`, from `standard/claim`, claims that `holds` returns `true` for every state reached from `start` by calling `step` any number of times. Each of the three is named, not written in place.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import Take, start, step from state module stock;

main: () => void uses Process
main = () => {
  Process.print(`${step(start, Take(1))}\n`);
};
```

```typescript
state module claims exports neverNegative;

import Machine, EveryState from pure module standard/claim;
import Event, start, step from state module stock;

// no number of events leaves fewer than none in stock
neverNegative: Machine<integer, Event>
neverNegative = EveryState(start, step, notNegative);

notNegative: (integer) => boolean
notNegative = (count) => count >= 0;
```

```typescript
state module stock exports Event, Add, Take, start, step;

type Event = Add | Take(Integer<0, 100>);

start: integer
start = 0;

step: (integer, Event) => integer
step = (count, event) => match event {
  Add          then count + 1
  Take(wanted) then if (wanted <= count) then count - wanted else count
};
```

```text
0
```

`verify/examples/vault` has a claim like this and its proof. `verify/examples/simplify` proves that simplifying an expression keeps its value, and `verify/examples/coverage` proves that the compiler's check that a `match` covers every case misses none: where it finds no value left over, every value of the types is matched. It also proves the other way round: a value the check reports as left over matches no arm, so a `match` that covers every case is not turned away. The proofs are about `compiler/exhaust.trl` itself. They take it that the compiler gives that check patterns that fit the types, and for the second, that no type has two cases of one name. `verify/examples/sets` proves that the sets of names the checker keeps effects in behave as sets, and that two with the same names are equal. `verify/examples/layout` proves that the words of a record's field are at the offset the code generator reads them from. `verify/examples/lexer` proves that the compiler's lexer gives tokens or an error for any source of up to 1,000,000,000 bytes: it never stops part way. `verify/examples/roles` proves that the compiler accepts a module's imports exactly when its role allows them, and that where it accepts the exports of a pure or state module, no name it offers is an effect and no exported value's type names one, at any depth and through the fields of unions. `verify/examples/unify` proves that type unification is sound: when `unify` says it made two types the same, following what each variable was bound to spells out the same type from both, leaving aside the effects on function types. It also proves that a variable limited to some basic types, such as the numeric ones, comes out of `unify` as one of them or as a variable limited to some of them. `verify/examples/substituting` proves what the checker does to a generic definition's type where it is used, for a type with no variable bound: each type parameter that has a type given is replaced by it wherever it stands, the types given to effects included, and nothing else changes. It leaves out effect parameters, where the types given to an effect are dropped ([issue 171](https://github.com/scootfoundation/trellis-lang/issues/171)). `verify/examples/effects` proves that no effect is lost where the checker takes the effects of one function type into another: once it says the second took them, it has every one. `verify/examples/answering` proves the check that a `query` or `mutation` clause calls or keeps `resume` on every path: where it accepts a body with no type variable bound, no way of choosing which branches and arms run, whether the right side of `&&` or `||` runs and whether an inner `try` is left early ends the clause without doing either. It takes it that an expression of type `never` gives no value, that a function value or `resume` itself counts as kept, and it says nothing of whether a kept `resume` is called later. `verify/examples/resuming` proves the check that a `query` or `mutation` clause can be an ordinary call, where `resume` hands its argument straight back: where it accepts a body, no run does anything with what `resume` gives but return it, or anything after it, and `resume` is not kept. It is for a body with no type variable bound, takes it that an `else if` holds an `if`, and says nothing of how `lower` compiles the call. `verify/examples/unpacking` proves a step of `unpack`, which gives a function the fields of a record it only reads: where the compiler's own check finds that a parameter is not needed whole, reading each field from the name it is now passed under gives the value the body gave with the record. It takes the same kind of expressions as below, and leaves the calls `unpack` sends to the new function to `verify/examples/redirecting`. That one proves that where a call's arguments are names, the call is of the new function, with the same effects handed on, and what `unpack` passes is, in order, each argument's value, or for one whose fields are taken, each of its fields. `verify/examples/fusion` proves the step of `inline` that makes one pass of a chain such as `map` over `map`, or `sum` over `map`: where the chain works out a value, the single pass works out the same one. It takes the functions in the chain to have no effects, and leaves it to the compiler to see that they have none. `verify/examples/loading` proves that the order the compiler checks modules in is right: where `load` gives one, every module comes after all it imports, and no name comes twice, whatever the files hold. `verify/examples/once` proves part of the check that a `once` value is used at most once: where `checkOnce` accepts a function whose body is an expression made of names (of constants and functions too), literals, operators, `if`, calls, effect operations, constructors with and without fields, records, lists, fields and indexing, no path through it reads a `once` value twice, and each it reads is a parameter. A second claim there covers bodies with `let`, `return`, `if` and `match`: where the check accepts a function, every `once` value or `resume` that a run of it reads was bound by a parameter, a `let` or a pattern, and has not been read since. A function value may be called where it is made, and a `try` may run one of its clauses before its block; each body is a run of its own, which starts with its own parameters, and `resume` in a clause that is not `final`. So neither can use a `once` value from around it. The second claim is for a body with no type variable bound. It takes the check's mark that a block returns on every path to be right. It says nothing of a run once it reaches a call that gives a function types. `verify/examples/splitting` proves a step of `split`, which binds a record a statement builds as its fields: where each value written is a name, on its own or over another name already held in fields, binding the parts and reading them gives each field the value the record would have held. The names bound are new ones, and each value keeps the type of its field where that is a basic type, a record's name or a type parameter. It also proves that rewriting a whole body keeps the value it returns, whichever of the records its statements write are bound as fields. It covers a body of `let`s that write records, on their own or over another, and read their fields, then returns a name; a body with a branch, a loop or a call is not covered. `verify/examples/looping` proves what a turn of the loop `split` makes passes on, where every argument is a name: working out what is bound and then what is passed gives each parameter, or each field of one passed as its fields, what its argument held. Only new names are passed, so changing one parameter cannot change what is still to be passed for another. `verify/examples/aliasing` proves what `split` does with the other names the copies `inline` makes give such a record: where `let`s bind a name to a name, ending in a name of the record, each field read is that record's, and the `let`s that name anything else are still bound, in order. It takes it that no field is written twice, as the checker makes sure. Which records are split, and values other than names, are not covered. `verify/examples/lifting` proves a step `inline` takes before copying a call: a number made another kind of number (`toSingle(dt)`) is worked out before the arguments ahead of it, and working them out in that order gives the same values and leaves the same names holding the same things, where no argument ahead of it calls anything. It takes arguments made of numbers, names, conversions, `-`, operators on two values, calls and what an inner copy binds. `verify/examples/inlining` proves part of `inline`: when the compiler copies a small function's body over a call, giving the parameters names of their own and binding the arguments to them, the copy works out the value the call did. It also proves one step of leaving a record unbuilt: binding its fields apart, and reading those, gives what building the record and reading it gave. And it proves a second step: reading a path such as `entry.account` where the name bound to it was read gives the same value. These take expressions made of names, literals, operators, records and calls, with no effects. `verify/examples/without` proves that `without`, which `specialize` uses to take an item out of a list for a copy it makes, leaves a list whose length is the input's less that item, where there is one. It says nothing of which item is taken out.

Over the whole of `unbuilt`, it proves that where the bindings and what uses them are tidy, as `claims.trl` sets out, every step meets what those two proofs ask and leaves them tidy. So no step turns a value into a different one, or into none, as a read of a field that is not there would. The proof does not show that working out what a step leaves ends without stopping. Tidy bindings may call named functions, but no call may read a name that the bindings give a value. Bindings that call a function value or a builtin, or that perform an effect, are not covered over the whole pass.

## What a proof is worth

A proof is checked by Lean's kernel, so a wrong step in it is not accepted. It still rests on these:

- **The claim.** A claim that says less than you meant can be proved and tell you little. Read `claims.trl` and what it imports.
- **The translation.** The proof is about the Lean written from your program. `tools/check_translation.py` runs programs both ways and compares them, which finds mistakes but cannot rule them out.
- **The compiled program.** Nothing is proved about the compiler's LLVM output, the runtime or C code.
- **Room to run.** Running out of stack or memory is not modelled, so "never stops" does not cover it.

## What can be translated

`integer` and ranges such as `Integer<0, 100>`, `boolean`, `string`, lists, maps, `Option`, records, unions, functions as values, `match`, `if`, `return`, `is`, `mutable`, and `map`, `filter`, `fold`, `all`, `sum` and `contains`. Your own functions can be generic over effects, where the functions they are given are ordinary inputs. Effects and `try` are translated when every clause ends by resuming, or is for a `final` operation. A claim handles native effects such as `Files` as it does any other, and so says what they give. Recursion needs no proof that it ends before something is proved about it.

`tools/verify.py` says so when a claim reaches something else. Lean can still refuse what is written, mostly where a function calls itself inside a function it passes to another. Not yet translated: a clause that keeps `resume` or does work after it, effects and operations with type parameters, a function generic over effects that is called where no effects are in use (`map`, `filter`, `fold` and `all` are fine), `number`, `single`, tasks, `decode` and `encode`, a `where` type in a claim's inputs, a `mutable` of a `try` read inside a function value, and a `return` in a `match` that is part of a larger expression. There are no generated test inputs yet: a claim is proved or not, and is not first tried on examples.

A claim is itself about a function that uses no effects, which may call functions that handle their own.

A map is a `Trellis.Map`, its entries in the order of their keys. A claim about a map it is given assumes `Trellis.Map.valid`, which every map a program makes meets. `get_set_self`, `get_set_other` and the lemmas beside them say what `get` finds after a change, and `verify/examples/register` proves claims with them.

A `string` is `Trellis.Text`, a list of bytes, as it is when the program runs, and `Trellis.text "..."` writes one out.

## Effects in a proof

A function that uses effects takes a handler for each, a record of its operations, and runs in `Trellis.E`, over the state the handlers keep. A `try` is `Trellis.handling`, and its mutables are that state. `verify/lean/Trellis.lean` has a lemma for what each step does from a state, such as `bind_run` and `read_run`, and `verify/examples/tally` proves a claim about a handler with them.

## Lean

The version in `verify/lean/lean-toolchain` is needed. Install it with [elan](https://github.com/leanprover/elan), or set `LEAN` to the path of its `lean`. `python3 tools/check_translation.py` checks the translation and the example proofs.
