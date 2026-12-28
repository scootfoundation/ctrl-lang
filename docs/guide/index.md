# ctrl

ctrl is a small, strict, immutable functional language where control flow is programmed with effect handlers. Its compiler is written in ctrl.

These pages describe **what works today**. Every example on them is compiled and run as a test. Press **Run** under an example to try it in your browser, or **Edit** to change it first. The first run downloads the compiler, about 25 MB. The [language reference](https://github.com/scootfoundation/ctrl-lang/blob/main/docs/reference.md) is the design for the whole language, and much of it is not built yet.

- [Playground](playground.html): write and run ctrl in your browser
- [Book search](books/): a small web app written in ctrl
- [Basics](basics.html): values, functions, control flow and types
- [Effects](effects.html): effects and handlers
- [Modules](modules.html): modules and their roles
- [Web pages](web.html): programs that run in a browser
- [Built-in functions and effects](library.html)
- [What is missing](limits.html)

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

import { Process } from module system;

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
