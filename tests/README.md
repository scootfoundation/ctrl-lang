# Tests

Each folder under `features/<feature>/` is one program. `main.trl` is its `shell module main`, and module `a/b` is `a/b.trl` in the same folder. The `standard/…` modules come from `library/standard/`.

## Programs that run

These have an `expected.txt` holding exactly what the program prints.

| File | Meaning |
| --- | --- |
| `expected.txt` | standard output |
| `status.txt` | exit status, when it is not 0 |
| `arguments.txt` | the program's arguments, one on each line |
| `files/` | copied into an empty folder, which the program runs in |
| `lists.txt` | what `trellisc lists` prints about the program |
| `ir.txt` | text the IR has to contain, one piece on each line, for what running the program cannot show |

A program that the runtime stops (a bad index, overflow, division by zero) keeps what it had printed, writes a message to standard error and exits with status 2.

## Programs that must not compile

These have no `expected.txt`. One line in one file ends in `// error: <reason>`. The compiler must report an error on that line. The reason is for the reader, and the compiler's message does not have to match it.

## What the tests assume

The plan and reference do not say these, so the tests settle them. Each can still change.

1. `Files` and `Process` are imported from `shell module standard/system`, which is `library/standard/system.trl`.
2. A test folder is the source root, as `src/` is in a project.
3. `toString` writes a `number` as the shortest text that reads back as the same value, with no `.0` on whole numbers: `3`, `3.5`, `0.30000000000000004`.
4. A parameter cannot reuse a local name that is already bound.
5. A statement may discard a value.
6. A case with values can be passed as a function, as in `map(list, Box)`.
7. `sum` works on a list of `integer` or of `number`.
8. A handler may cover an `external` effect.
9. An `external effect` that the runtime does not supply is declared in a `trusted` module, and its operations are the C functions of the same names. A test's `.c` files are compiled and linked with it.

## Checking the tests themselves

`python3 tools/run_tests.py` compiles and runs them. `python3 tools/check_tests.py` parses every program with the grammar and checks that each feature has at least one of each kind.
