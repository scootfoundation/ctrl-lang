# Working on Trellis

- `docs/guide/` is the public site, published by `.github/workflows/pages.yml`. It describes the language as it works today. Any change to what the compiler accepts or does must update it in the same pull request, including `limits.md`.
- `docs/guide/index.md` is the front page and guided tour, where the drawings and the showing off go. Be really terse there and write plainly: say what a feature is and what it is for, with no slogans or marketing. Its headings name the feature; the garden theme stays in the examples and drawings. The other pages are reference: plain, and complete.
- Lay out example code (the site's and `examples/`) from most to least important: module line and imports, core types and effects, the entry point, exported and critical functions, then utilities. On a page, the modules of a program go `shell`, `state`, `pure`, with `main` first.
- `python3 tools/check_docs.py` compiles and runs every example on the site. Run it with `tools/run_tests.py`, `tools/check_grammar.py` and `tools/check_tests.py`.
- `<!-- note: «text on a line» What is new here. -->` before an example outlines that text and shows those words when it is pointed at or tapped. The front page uses these to point things out. In a program of several files, a file with no note starts folded if another has one.
- `<!-- vary: add(«3|1|8») -->` before an example makes that value a button on the site; the first choice is the one in the source.
- The site looks engraved: ink on pale paper, pear yellow for what is live, red only for what does not compile. `assets/engraving.js` draws the plants and says what each part means; keep to that in new drawings.
- `<figure class="drawing" data-drawing="run"></figure>` puts a drawing from `assets/drawings.js` on a page. It reads its values from the next example in that section and follows its buttons, so change them together.
- `docs/guide/playground/highlight.js` colours the code on the site; its keywords are those of `docs/grammar.md`.
- `docs/guide/playground.html` runs Trellis in the browser. `tools/playground/build.mjs` builds what it loads and runs the site's examples that way; The examples on the other pages run through the same worker (`playground/examples.js`), except those `playground/runnable.js` rules out. `playground/wasmify.js` depends on the form of the IR the compiler writes.
- `./trellis --web` builds a program for a web page: `library/standard/browser.trl`, the `Page` section of the runtime and `web/loader.js` have to agree. No test runs them in a browser, so try `examples/counter` in one after changing them.
- `libraries/` holds libraries that are not part of the language. `libraries/web/` is the web UI library; `docs/guide/ui.md` describes it, and `tests/features/external/web-ui/` drives it.
- The compiler in `compiler/` builds from `seed/trellisc.ll`; see `docs/compiler.md` before using a new language feature in it.
- Raise a bug you notice and are not fixing in your current change as a GitHub issue, with what reproduces it, after checking that no open issue covers it. This goes for subagents too. Open issues are cleared out daily.
