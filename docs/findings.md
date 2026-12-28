# Where ctrl made the compiler awkward

Notes from writing the compiler in ctrl, as the [build plan](build-plan.md) asks. This covers the whole compiler: lexer, parser, checker and code generator.

| Finding | What happened | A possible fix |
| --- | --- | --- |
| Pure modules could not use effects | A parser needs an error exit and a read position, which are effects. Settled: a pure module may use effects it handles itself. | Done |
| Every imported case is listed by name | `parser.ctrl` imported about 70 names from `syntax.ctrl`. Settled: importing a type brings its cases. | Done |
| Unions could not be compared | Token kinds are strings for this reason. Settled: `==` works on unions whose cases carry no values. | Done |
| A local could not reuse a module-level name | `body`, `item` and `case` wanted to be both. Settled: a local hides a module name. | Done |
| No catch-all arm in `match` | `TNode` has 26 cases. A function that treats most of them alike repeats the same line 20 times or more, in `check.ctrl` and `lower.ctrl`, and adding a case means finding each one. This was the largest source of bulk. | Done: a last `_` arm. It folded the repeated arms of 53 matches. A function that walks a whole tree still lists every case, so that a new one is noticed. |
| A pure module cannot share an error exit | Once roles were checked, `errors.ctrl` could not export `effect Fail` to the pure `lexer` and `parser`, so each declares its own and turns it into a `Result`. | Let a pure module export an effect that only `final` operations make up |
| Data and the code that works on it split apart | `typed.ctrl` is pure and needs the type of types, which sat in `types.ctrl` beside the `Types` effect. The data moved to a new module, `shapes`. | None needed |
| A module that only passes an effect on is a shell module | `types`, `world`, `check` and `lower` need the type store or the error exit from their caller, so none of them can be `pure` or `state`, although they touch nothing outside. | Let a pure module export functions that use effects, as long as none is external |
| `if` gives no value, and there are no tuples | Choosing between two values takes a helper function or a `return`, and returning two things takes a named record or a one-case union. | Done: `if (c) then a else b`. Tuples are still missing. |
| Reserved words and no underscores | A tree has natural names such as `module`, `type`, `then` and `effect`, which all had to be spelled another way. | Allow `_` in names |
| No literal or boolean patterns | A condition cannot be matched on. | Done: `if` as a value |
| Clauses with work after the answer are verbose | A read position takes a `mutable`, an effect and two clauses. It reads well after that. | None needed |

The ban on underscores is a choice the compiler made, not one in the reference.

## What worked well

- Effects as a store. The type checker's variables are a `Types` effect handled once, around checking and code generation. No function has to pass a substitution along, and nothing has to be rewritten after solving.
- Effects as an output buffer. `lower.ctrl` emits instructions through a `Code` effect. A closure's body is built by installing a new handler, which is the whole of the nesting logic.
- Compile errors as one `final` operation. No function returns a result type to carry them.
