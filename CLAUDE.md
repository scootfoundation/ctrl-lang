# Working on ctrl

- `docs/guide/` is the public site, published by `.github/workflows/pages.yml`. It describes the language as it works today. Any change to what the compiler accepts or does must update it in the same pull request, including `limits.md`.
- `python3 tools/check_docs.py` compiles and runs every example on the site. Run it with `tools/run_tests.py`, `tools/check_grammar.py` and `tools/check_tests.py`.
- The compiler in `compiler/` builds from `seed/ctrlc.ll`; see `docs/compiler.md` before using a new language feature in it.
