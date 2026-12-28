# Working on ctrl

- `docs/guide/` is the public site, published by `.github/workflows/pages.yml`. It describes the language as it works today. Any change to what the compiler accepts or does must update it in the same pull request, including `limits.md`.
- `python3 tools/check_docs.py` compiles and runs every example on the site. Run it with `tools/run_tests.py`, `tools/check_grammar.py` and `tools/check_tests.py`.
- `docs/guide/playground/highlight.js` colours the code on the site; its keywords are those of `docs/grammar.md`.
- The `<figure class="trace">` pictures on the site show code and results from the example before them; change them together. `check_docs.py` checks the code, not the results.
- `docs/guide/playground.html` runs ctrl in the browser. `tools/playground/build.mjs` builds what it loads and runs the site's examples that way; The examples on the other pages run through the same worker (`playground/examples.js`), except those `playground/runnable.js` rules out. `playground/wasmify.js` depends on the form of the IR the compiler writes.
- `./ctrl --web` builds a program for a web page: `library/standard/browser.ctrl`, the `Page` section of the runtime and `web/loader.js` have to agree. No test runs them in a browser, so try `examples/counter` in one after changing them.
- The compiler in `compiler/` builds from `seed/ctrlc.ll`; see `docs/compiler.md` before using a new language feature in it.
