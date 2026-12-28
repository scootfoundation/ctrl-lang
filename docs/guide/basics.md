# Basics

[Home](index.html)

## Values and names

A name is bound once. `mutable` makes a name that can be assigned again. Every value is immutable: changing a list or a record makes a new one.

```typescript
shell module main exports { main };

import { Process } from module system;

main: () => void uses Process
main = () => {
  name = "Ada";
  mutable total = 40;
  total = total + 2;
  Process.print(name + " " + toString(total) + "\n");
};
```

```text
Ada 42
```

Names are letters and digits, with no underscores. Comments run from `//` to the end of the line.

## Types

| Type | Values |
| --- | --- |
| `integer` | Whole numbers of 64 bits. Overflow and division by zero stop the program. |
| `number` | 64-bit floating point, written with a point, as in `1.5` |
| `boolean` | `true` and `false` |
| `string` | Bytes of UTF-8 text |
| `List<T>` | Written `[1, 2, 3]` |
| `Map<K, V>` | Made with `emptyMap()` |
| `Option<T>` | `Some(value)` or `None` |
| `void`, `never` | No value, and a function that does not return |

## Functions

Every top-level function has a type line followed by its definition. A body is one expression or a block. A block gives its value with `return`. Calls in tail position do not grow the stack, which is how ctrl repeats: there are no loop statements.

```typescript
shell module main exports { main };

import { Process } from module system;

double: (integer) => integer
double = n => n * 2;

sumTo: (integer, integer) => integer
sumTo = (n, total) => {
  if (n == 0) { return total; }
  return sumTo(n - 1, total + n);
};

twice<T>: (T => T, T) => T
twice = (f, x) => f(f(x));

main: () => void uses Process
main = () => {
  Process.print(toString(twice(double, 5)) + "\n");
  Process.print(toString(sumTo(1000000, 0)) + "\n");
  big = [1, 2, 3, 4] |> filter((n) => n > 2) |> map(double);
  Process.print(toString(sum(big)) + "\n");
};
```

```text
20
500000500000
14
```

`x |> f(a)` means `f(x, a)`. A function of one argument can be written `x => x * 2`.

## Any number of arguments

`...` before the last parameter's type accepts any number of values, which arrive as a list. `...` also spreads a list into such a function.

```typescript
shell module main exports { main };

import { Process } from module system;

total: (...integer) => integer
total = (...values) => sum(values);

main: () => void uses Process
main = () => {
  scores = [3, 5, 8];
  Process.print(toString(total(1, 2) + total() + total(...scores)) + "\n");
};
```

```text
19
```

## Records and unions

A record names its fields. A union is one of several cases, and `match` must cover all of them. There is no catch-all arm and there are no literal patterns. A list is matched with `[]` and `[first, ...rest]`.

```typescript
shell module main exports { main };

import { Process } from module system;

type Point: { x: integer, y: integer };

type Shape = Dot(Point) | Line(Point, Point);

describe: (Shape) => string
describe = (shape) => match shape {
  Dot(at)        then "a dot at " + toString(at.x)
  Line(a, b)   then "a line of width " + toString(b.x - a.x)
};

count: (List<Shape>) => integer
count = (shapes) => match shapes {
  []               then 0
  [first, ...rest] then 1 + count(rest)
};

main: () => void uses Process
main = () => {
  start = { x: 1, y: 2 };
  end = { ...start, x: 10 };
  shapes = [Dot(start), Line(start, end)];
  Process.print(describe(shapes[1]) + "\n");
  Process.print(toString(count(shapes)) + "\n");
  ages = set(emptyMap(), "Ada", 36);
  match get(ages, "Ada") {
    Some(age) then { Process.print(toString(age) + "\n"); }
    None then {}
  };
};
```

```text
a line of width 9
2
36
```
