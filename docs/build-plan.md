# Trellis: build plan for a self-hosting compiler

This is a brief for whoever builds the compiler. The language reference is `reference.md`, beside this file. Where the two differ, this plan wins for the subset. No Trellis code has ever been compiled or run.

## Goal

A Trellis compiler written in Trellis. A throwaway Python compiler gets it started. Both emit textual LLVM IR, and `clang` turns that into a binary.

## Decisions already made (agreed with the language owner)

1. Python bootstrap compiler first, deleted once Trellis compiles itself.
2. The bootstrap compiler type checks.
3. The bootstrap compiler never frees memory.
4. Tail calls are automatic and guaranteed. No `become` keyword yet.
5. Built-in strings operations, `Map<K, V>`, and an `integer` type.
6. Nested patterns, with `_` allowed only inside another pattern.
7. Record update: `{ ...record, field: value }`.
8. Several effects are written in braces: `uses {Store, Stop}`. One may be bare.
9. A few `external` effects for files and arguments.

## The subset

**In:** modules and imports (role keywords are parsed and not enforced); top-level type lines; records and record update; unions and generics; `match` with nested and list patterns, checked for exhaustiveness; `if`; lambdas and closures; `mutable`; `number`, `integer`, `boolean`, `string`, `List<T>`, `Map<K, V>`, `Option<T>`; pipes; `uses` checking; `try`/`handle`; `final` operations; `query` and `mutation` clauses that end in `return resume(x)`; `external` effects.

**Out (reject with a clear error):** `pause`; clauses that do work after `resume` or store it; `once`; `where`, `is`, `decode`; `Integer<a, b>`; `Reply`; `using` and `onRelease`; variadics; `Heap`; `trusted`; role enforcement; `check` and `model`.

## Details the reference does not settle

These were filled in to unblock the work. Change them if they cause trouble, and tell the owner.

**Numbers.** `integer` is 64-bit signed. A literal without a decimal point takes `integer` or `number` from what is expected, including from how the value is used later in the same function, and is `integer` otherwise. A constant outside a function needs a type line to be a `number`. The two never mix without `toNumber` or `truncate`. `/` on integers truncates toward zero. `%` is added. Overflow and division by zero stop the program.

**Strings.** Immutable bytes, UTF-8. `length(s)`, `byteAt(s, i)`, `slice(s, from, to)` (`to` excluded), `join(list, separator)`, `+` to concatenate, `toString(x)` for integers and numbers, `==`, `!=`. Parsing numbers is written in Trellis. No templates.

**Lists.** As in the reference. An index out of range stops the program.

**Maps.** `emptyMap()`, `get(map, key): Option<V>`, `set(map, key, value)`, `remove(map, key)`, `keys(map)`. Keys are `integer` or `string`. `keys` returns them sorted, so output never depends on hashing.

**`contains` and `==`.** Work on `integer`, `number`, `boolean` and `string` only. Generic code takes an equality function.

**Patterns.** Constructors, names, `_`, `[]`, `[head, ...tail]`, nested to any depth. `_` cannot be a whole arm, but `Pair(_, _)` can, and it is a catch-all. Literal patterns are out.

**Blocks.** `return` inside a block in a `match` arm returns from the function. `{` after `=>` or `then` opens a block unless it is followed by `name:` or `...`, which makes it a record.

**Modules.** Module `a/b` is the file `src/a/b.trl`. Import cycles are an error. No renaming.

**Tail calls.** A call in return position reuses the frame, including between different functions. A call inside `try` is not a tail call. Use LLVM `tailcc` with `musttail`.

**Effects.** Handlers are found lexically, as the reference describes (evidence passing). A tail-resuming clause compiles to an ordinary call. A `final` operation can be compiled as a tagged early return, which is simpler than unwinding with `setjmp`.

**Entry point.** `main: () => void uses {...}` in `shell module main`. The runtime supplies these:

```
external effect Files {
  query read: (string) => Option<string>;
  mutation write: (string, string) => boolean;
}

external effect Process {
  query arguments: () => List<string>;
  mutation print: (string) => void;
  final exit: (integer) => never;
}
```

The compiler writes a `.ll` file, and a shell script runs `clang` on it.

## Risks to design around

1. **Copying without reference counts.** With no uniqueness information, every `set` or append must copy, and a compiler doing that on large tables is quadratic. Back `List` and `Map` with persistent trees in the runtime so an update copies little.
2. **Memory use.** Never freeing is fine only while the peak stays modest. Measure it at milestone 7.
3. **Determinism.** The bootstrap test needs identical output: no hashing order, addresses or timestamps in the IR.
4. **Deep recursion.** Walking syntax trees uses stack. Run with a large stack.
5. **A loop inside a handler** must not install a new handler each time round.

## Build order

Each milestone ends with something that runs. Do them in order.

| # | Build | Done when |
| --- | --- | --- |
| 0 | A written grammar for the subset, including `;` rules and operator precedence | every example in the reference that is inside the subset parses on paper, or the reference is corrected |
| 1 | Test programs: `tests/<name>/*.trl` with expected output, plus programs that must fail with a given error line | each feature in the subset has at least one of each |
| 2 | Python: lexer, parser, module loading | all tests parse |
| 3 | Python: names, types, `uses`, exhaustiveness | all must-fail tests fail correctly |
| 4 | Small runtime in C (allocation, strings, lists, maps, files) and IR for functions, data, `match`, closures, tail calls | the tests without effects pass |
| 5 | Effects: `final`, tail-resuming clauses, externals | all tests pass |
| 6 | Write the compiler in Trellis, one stage at a time: lexer, parser, checker, IR output. Compile each with the Python compiler and compare its results with the Python stage | the Trellis compiler passes all tests |
| 7 | Bootstrap: Python builds A; A compiles the source to B; B compiles it to C | the IR from B and C is identical |
| 8 | Save a known-good IR file to build from, then delete the Python | a clean checkout builds with only `clang` |
| 9 | Grow in Trellis only: reference counting with reuse, role checks, the rest of effects, `where` and `decode`, `Reply`, then `check` and models | each with tests first |

For milestone 6, lay modules out by subject (syntax, names, types, lowering), with `pure` and `state` modules for the work and `shell` only at the edges. This is the first real test of whether the language's structure holds up, so write down what was awkward.

## Needed before starting

- A repository to build in.
- `clang` with `tailcc` support. A small `musttail` test worked on LLVM 18.1.3.

## Questions to bring back to the owner

- Anything in "Details the reference does not settle" that turns out wrong.
- Where the language made the compiler awkward to write.
- Later, before milestone 9: how cycles from shared mutable cells are handled, and how `external` operations declare the effects of functions they are given.
