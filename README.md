# Trellis

A small, strict, immutable functional language where control flow is programmed with effect handlers. The [compiler](docs/compiler.md) for the subset is written in Trellis and builds itself.

- [The language as it works today](https://scootfoundation.github.io/trellis-lang/), the public site
- [Language reference](docs/reference.md), a draft of the whole language
- [Build plan](docs/build-plan.md) for a compiler written in Trellis
- [Grammar](docs/grammar.md) of the subset the first compiler accepts
- [Test programs](tests/README.md) the compiler has to pass
- [Findings](docs/findings.md) from writing the compiler in Trellis

To build a program: `./trellis <folder holding main.trl> <program>`. This needs only clang; the first run also builds the compiler. `.c` files in the folder are linked in as [native code](https://scootfoundation.github.io/trellis-lang/native.html).

To run the tests: `python3 tools/run_tests.py`. `tools/check_grammar.py`, `tools/check_tests.py` and `tools/check_docs.py` check the grammar, the test programs and the examples on the site. These tools need Python 3. To check the translation to Lean and the example proofs, with [Lean installed](docs/guide/proofs.md#lean): `python3 tools/check_translation.py`. `tools/bench.py` times the compiler and the programs it builds.
