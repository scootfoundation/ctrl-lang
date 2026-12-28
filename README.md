# ctrl

A small, strict, immutable functional language where control flow is programmed with effect handlers. There is no compiler yet, only its grammar and test programs.

- [Language reference](docs/reference.md), a draft of the whole language
- [Build plan](docs/build-plan.md) for a compiler written in ctrl
- [Grammar](docs/grammar.md) of the subset the first compiler accepts
- [Test programs](tests/README.md) the compiler has to pass

`python3 tools/check_grammar.py` checks the grammar against the reference's examples and `tests/grammar/`. `python3 tools/check_tests.py` checks that the test programs parse and cover each feature. Both need only Python 3.
