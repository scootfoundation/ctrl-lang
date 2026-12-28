# Where ctrl made the compiler awkward

Notes from writing the compiler in ctrl, as the [build plan](build-plan.md) asks. So far this covers the lexer and parser.

| Finding | What happened | A possible fix |
| --- | --- | --- |
| Pure modules could not use effects | A parser needs an error exit and a read position, which are effects. Settled: a pure module may use effects it handles itself. | Done |
| Every imported case is listed by name | `parser.ctrl` imports about 70 names from `syntax.ctrl`, and so does `dump.ctrl`. | Importing a type brings its cases |
| Unions cannot be compared | Token kinds are strings, because a union of kinds would need a `match` for every test. | `==` on unions without fields |
| A local cannot reuse a module-level name | `body`, `item` and `case` wanted to be both. | Let a local hide a module-level name |
| Reserved words and no underscores | A tree has natural names such as `module`, `type`, `then` and `effect`, which all had to be spelled another way. | Allow `_` in names |
| No literal or boolean patterns | Choosing a string by a condition takes a helper function. | An `if` that gives a value |
| Clauses with work after the answer are verbose | A read position takes a `mutable`, an effect and two clauses. It reads well after that. | None needed |

The names rule for locals and the ban on underscores are choices the bootstrap compiler made, not ones in the reference.
