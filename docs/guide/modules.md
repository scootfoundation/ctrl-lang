# Modules

A program is a folder. Each file holds one module, named like the file, and a program starts at `main` in `main.trl`. A module lists what it exports, and others import by name, saying which [role](#roles) the module has: `from pure module shapes`. Importing a type also brings in the cases it exports. Two imports cannot give the same name to two different things: the compiler reports `say is already imported`.

No function is available without an import. The ones that come with Trellis are in the [standard modules](library.md), and names starting `standard/` are kept for them.

```typescript
pure module shapes exports { Shape, Square, Circle, area };

type Shape = Square(number) | Circle(number);

area: (Shape) => number
area = (shape) => match shape {
  Square(side)   then side * side
  Circle(radius) then 3.14 * radius * radius
};
```

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { Shape, Square, area } from pure module shapes;
import { toString } from pure module standard/number;

main: () => void uses Process
main = () => {
  Process.print(toString(area(Square(2.0))) + "\n");
};
```

```text
4
```

## Libraries

Modules that several programs share go in a folder of their own, a library. A program names the libraries it uses in a file called `library.paths` beside `main.trl`, one folder on each line, from the program's folder:

```
../../libraries
```

A module is then imported as usual: `words/english` is the program's `words/english.trl`, or the one in a library. It has to be in just one of those places, so the order of the lines makes no difference, and a module in two of them does not compile.

A library holds Trellis only. C files in it are not compiled, and a `library.paths` of its own is not read.

## Roles

Every module has a role, which limits what it can import and export.

| Role | What it is for | May import |
| --- | --- | --- |
| `pure` | Functions and types | `pure` modules |
| `state` | A program's states and the steps between them | `pure` and `state` modules |
| `shell` | Anything that lets an effect out, including to the outside world | Any module |

A module can import from its own shelter or a safer one:

A role can have `trusted` in front, for a module that wraps [native code](native.md).

A `pure` or `state` module may use effects that it handles itself, and may pass through the effects of a function given to it. It cannot export an effect, or anything whose type names one.

The compiler rejects a module that goes past its role:

```typescript
pure module main exports { main };

import { Process } from shell module standard/system;   // error: a pure module cannot import standard/system, a shell module

main: () => void
main = () => {};
```
