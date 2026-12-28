# ctrl

A small, strict, immutable functional language where control flow is programmed with effect handlers. There is no compiler yet.

- [Language reference](docs/reference.md), a draft of the whole language
- [Build plan](docs/build-plan.md) for a compiler written in ctrl
- [Grammar](docs/grammar.md) of the subset the first compiler accepts

`python3 tools/check_grammar.py` checks the grammar against the reference's examples and `tests/grammar/`. It needs only Python 3.
