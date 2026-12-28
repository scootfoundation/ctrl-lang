# Modules

A program is a folder. Each file holds one module, named like the file, and a program starts at `main` in `main.ctrl`. A module lists what it exports, and others import by name, saying which [role](#roles) the module has: `from pure module shapes`. Importing a type also brings in the cases it exports.

No function is available without an import. The ones that come with ctrl are in the [standard modules](library.md), and names starting `standard/` are kept for them.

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

## Roles

Every module has a role, which limits what it can import and export.

<div class="roles">
  <div class="role shell"><strong>shell</strong><span>talks to the outside world</span></div>
  <div class="may">↓ may import ↓</div>
  <div class="role state"><strong>state</strong><span>states and the steps between them</span></div>
  <div class="may">↓ may import ↓</div>
  <div class="role pure"><strong>pure</strong><span>functions and types</span></div>
</div>

| Role | What it is for | May import |
| --- | --- | --- |
| `pure` | Functions and types | `pure` modules |
| `state` | A program's states and the steps between them | `pure` and `state` modules |
| `shell` | Anything that lets an effect out, including to the outside world | Any module |

A `pure` or `state` module may use effects that it handles itself, and may pass through the effects of a function given to it. It cannot export an effect, or anything whose type names one.

The compiler rejects a module that goes past its role:

```typescript
pure module main exports { main };

import { Process } from shell module standard/system;   // error: a pure module cannot import standard/system, a shell module

main: () => void
main = () => {};
```
