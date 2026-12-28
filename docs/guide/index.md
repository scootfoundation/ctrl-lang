# Trellis

Trellis is a small, strict, immutable functional language where control flow is programmed with effect handlers. Its compiler is written in Trellis.

<p class="actions"><a class="primary" href="tour.html">Take the tour</a> <a href="playground.html">Open the playground</a></p>

## A program, drawn

In the drawings on this site, the trellis is the code you wrote and the plant is that code running. Here `work` performs four operations. `counted` handles three of them and answers. The last one is `Fail`, which ends `work` and goes to `main`.

<figure class="drawing" data-drawing="run"></figure>

The tour has [the source](tour.html#effect-handlers), with values you can change.

## A booking that undoes itself

Make any desk full and book the trip. `trip` asks for a flight, a hotel and a car, and says nothing about undoing: its handler remembers what it holds, and cancels it if a desk turns out to be full. **Only plan it** runs the same `trip` with a handler that books nothing. This page is written in Trellis and compiled to WebAssembly, and beside it is the module that makes the decisions. The tour [walks through it](tour.html#a-worked-example).

<div class="demo" data-app="booking" data-file="booking.trl"></div>

## Pages

Start with the [tour](tour.html): a walk through the language from first values to a worked example that uses everything together. The reference pages are for looking things up.

- [Basics](basics.html): values, functions, control flow and types
- [Effects](effects.html): effects and handlers
- [Tasks](concurrency.html): running work on several cores
- [Modules](modules.html): modules and their roles
- [Web pages](web.html): programs that run in a browser
- [Web UI library](ui.html): apps built from a state, a view and an update
- [Native code](native.html): calling C
- [Standard modules](library.html)
- [What is missing](limits.html)
- [Book search](books/): a small web app written in Trellis

These pages describe **what works today**. Every example on them is compiled and run as a test. Press **Run** under an example to try it in your browser, or **Edit** to change it first. The first run downloads the compiler, about 25 MB. The [language reference](https://github.com/scootfoundation/trellis-lang/blob/main/docs/reference.md) is the design for the whole language, and [much of it is not built yet](limits.html).

## Try it

You need clang. The compiler has only been tried on x86-64 Linux.

```
git clone https://github.com/scootfoundation/trellis-lang
cd trellis-lang
mkdir hello
```

Save this as `hello/main.trl`:

```typescript
shell module main exports main;

import Process from shell module standard/system;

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
./trellis hello hello-program
./hello-program
```
