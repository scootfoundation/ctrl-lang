# ctrl

A small, strict, immutable functional language where control flow is programmed with effect handlers. There are two [compilers](docs/compiler.md) for the subset: one written in ctrl, and a throwaway one in Python that builds it. They give identical output.

- [Language reference](docs/reference.md), a draft of the whole language
- [Build plan](docs/build-plan.md) for a compiler written in ctrl
- [Grammar](docs/grammar.md) of the subset the first compiler accepts
- [Test programs](tests/README.md) the compiler has to pass
- [Findings](docs/findings.md) from writing the compiler in ctrl

To build a program: `./ctrl <folder holding main.ctrl> <program>`. To run the tests: `python3 tools/run_tests.py`, or with `--ctrl` to compile them with the compiler written in ctrl. `python3 tools/compare_stages.py` compares the two compilers. Both need Python 3 and clang. `tools/check_grammar.py` and `tools/check_tests.py` check the grammar and the test programs.

