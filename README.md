# ctrl

A small, strict, immutable functional language where control flow is programmed with effect handlers. The compiler written in ctrl does not exist yet. A throwaway [compiler in Python](docs/compiler.md) builds the subset.

- [Language reference](docs/reference.md), a draft of the whole language
- [Build plan](docs/build-plan.md) for a compiler written in ctrl
- [Grammar](docs/grammar.md) of the subset the first compiler accepts
- [Test programs](tests/README.md) the compiler has to pass
- [Findings](docs/findings.md) from writing the compiler in ctrl

To build a program: `./ctrl <folder holding main.ctrl> <program>`. To run the tests: `python3 tools/run_tests.py`. Both need Python 3 and clang. `tools/check_grammar.py` and `tools/check_tests.py` check the grammar and the test programs.

