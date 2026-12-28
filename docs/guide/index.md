# ctrl

<div class="hero">
  <div>
    <h1>Control flow<br>you can <em>program</em></h1>
    <p>ctrl is a small, strict, immutable functional language where control flow is programmed with effect handlers. Its compiler is written in ctrl.</p>
    <div class="hero-links">
      <a href="effects.html">See how effects flow</a>
      <a href="playground.html">Open the playground</a>
    </div>
  </div>
  <pre class="hero-code highlight" aria-label="A handler answering an operation"><code><span class="k">effect</span> <span class="kt">Ask</span> {
  <span class="k">query</span> ask: () =&gt; <span class="kt">integer</span>;
}

<span class="k">try</span> {
  <span class="k">return</span> <span class="kt">Ask</span>.ask() + <span class="mi">1</span>;
} <span class="k">handle</span> {
  <span class="k">on</span> <span class="kt">Ask</span>.ask <span class="k">do</span> () =&gt; <span class="k">resume</span>(<span class="mi">41</span>);
}</code></pre>
</div>

## Play it

This game is written in ctrl and compiled to WebAssembly. Use the buttons, or click the game and use the arrow keys. The code beside it is all of it: walking into a wall performs `Wall.bump`, and the handler leaves you where you were.

<div class="demo" data-app="maze"></div>

## The idea

Code asks for something by performing an operation. A handler further out decides what happens, and can send an answer back.

<div class="loop" role="img" aria-label="Your code performs an operation, a handler receives it, and resume sends the answer back.">
  <div class="loop-box"><strong>Your code</strong><span>asks</span></div>
  <div class="loop-wire"><b>perform</b><i class="out"></i><i class="in"></i><b>resume</b></div>
  <div class="loop-box"><strong>A handler</strong><span>decides</span></div>
</div>

## Explore

<div class="cards">
  <a href="basics.html"><b>x =&gt;</b><strong>Basics</strong>Values, functions, control flow and types</a>
  <a href="effects.html"><b>↺</b><strong>Effects</strong>See where control goes</a>
  <a href="modules.html"><b>{ }</b><strong>Modules</strong>Modules and their roles</a>
  <a href="web.html"><b>&lt;/&gt;</b><strong>Web pages</strong>Programs that run in a browser</a>
  <a href="books/"><b>⌕</b><strong>Book search</strong>A small web app written in ctrl</a>
  <a href="library.html"><b>ƒ</b><strong>Standard modules</strong>What comes with ctrl, and how to import it</a>
</div>

These pages describe **what works today**. Every example on them is compiled and run as a test. Press **Run** under an example to try it in your browser, or **Edit** to change it first. The first run downloads the compiler, about 25 MB. The [language reference](https://github.com/scootfoundation/ctrl-lang/blob/main/docs/reference.md) is the design for the whole language, and [much of it is not built yet](limits.html).

## Try it

You need clang. The compiler has only been tried on x86-64 Linux.

```
git clone https://github.com/scootfoundation/ctrl-lang
cd ctrl-lang
mkdir hello
```

Save this as `hello/main.ctrl`:

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;

main: () => void uses Process
main = () => {
  Process.print("hello\n");
};
```

```text
hello
```

Then build and run it. The first build also builds the compiler.

```
./ctrl hello hello-program
./hello-program
```
