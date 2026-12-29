# Basics

## Values and names

A name is bound once. `mutable` makes a name that can be assigned again. Every value is immutable: changing a list or a record makes a new one.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;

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

A name defined outside every function, with a type line, is a constant: `gravity: number` then `gravity = -9.8;`. It is worked out the first time it is used and kept, so a long list or a matrix there is built once.

## Templates

Text in backticks is a template. `${value}` puts a `string`, `integer`, `number`, `single` or `boolean` into it, and it may run over lines.

```typescript
shell module main exports main;

import Process from shell module standard/system;

main: () => void uses Process
main = () => {
  name = "Ada";
  count = 2;
  Process.print(`Hello ${name}, you have ${count} new message${if (count == 1) then "" else "s"}.\n`);
};
```

```text
Hello Ada, you have 2 new messages.
```

## Html blocks

A backtick touching the name `html` starts a block of markup, which is another way of writing function calls. `<p class="note">Hi ${name}</p>` is `p([class("note")], [text(`Hi ${name}`)])`. Each tag and attribute is the function of that name in the module `html` came from, and so is `text`, so a misspelled one does not compile. Only `html` is imported by name, and the whole block is passed to it.

| Written | What it means |
| --- | --- |
| `name="words"`, `name={value}` | The attribute's function, given the value. `name` alone gives it `true`, and `type` calls `typeAttribute`. |
| `<br />` | A call with attributes only. `<p></p>` also gives a list of children. |
| `${value}` in text | The value shown as text, as in a template |
| `{value}`, `{...list}` | A child, or several |

A block holds one element. In its text the spaces around a line break go, with the break, and the lines left are joined by one space. A `\` before `<`, `{`, `$` or a backtick writes that character.

This module of tags gives strings. The [web UI library](ui.md) is one that gives pages.

```typescript
pure module tags exports html, p, em, text, class;

import join from pure module standard/string;

html: (string) => string
html = (page) => page;

p: (List<string>, List<string>) => string
p = (attributes, children) => "<p" + join(attributes, "") + ">" + join(children, "") + "</p>";

em: (List<string>, List<string>) => string
em = (attributes, children) => "<em>" + join(children, "") + "</em>";

text: (string) => string
text = (words) => words;

class: (string) => string
class = (names) => " class=" + names;
```

```typescript
shell module main exports main;

import Process from shell module standard/system;
import html from pure module tags;

main: () => void uses Process
main = () => {
  name = "Ada";
  Process.print(html`<p class="note">Hello <em>${name}</em></p>` + "\n");
};
```

```text
<p class=note>Hello <em>Ada</em></p>
```

## Types

| Type | Values |
| --- | --- |
| `integer` | Whole numbers of 64 bits. Overflow and division by zero stop the program. |
| `number` | 64-bit floating point, written with a point, as in `1.5` |
| `single` | [32-bit floating point](#single) |
| `boolean` | `true` and `false` |
| `string` | Bytes of UTF-8 text |
| `List<T>` | Written `[1, 2, 3]` |
| `Map<K, V>` | Made with `emptyMap()` |
| `Option<T>` | `Some(value)` or `None` |
| `void`, `never` | No value, and a function that does not return |

### single

A `single` holds about 7 significant digits where a `number` holds about 16. It is for data that is sent or computed on in bulk, such as positions in a 3D scene.

A literal with a point is a `single` where one is wanted, and a `number` otherwise. So is a whole-number literal. A `single` and a `number` do not mix: `toSingle` and `fromSingle`, from `standard/single`, convert between them. `toSingle` rounds to the nearest `single`, and the result of each operation on two `single`s is rounded the same way.

A record holds two `single`s in the 8 bytes of one `number`, where their fields come next to each other in alphabetical order. A `single` anywhere else takes 8 bytes.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import toSingle, fromSingle from pure module standard/single;

main: () => void uses Process
main = () => {
  big = toSingle(16777216.0);
  Process.print(`${big + 1.0} ${big + 2.0}\n`);
  Process.print(`${fromSingle(toSingle(0.1))}\n`);
};
```

```text
16777216 16777218
0.10000000149011612
```

## Functions

Every top-level function has a type line followed by its definition. A body is one expression or a block. A block gives its value with `return`. Calls in tail position do not grow the stack, which is how Trellis repeats: there are no loop statements.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import sum, map, filter from pure module standard/list;
import toString from pure module standard/number;

main: () => void uses Process
main = () => {
  Process.print(toString(twice(double, 5)) + "\n");
  Process.print(toString(sumTo(1000000, 0)) + "\n");
  big = [1, 2, 3, 4] |> filter((n) => n > 2) |> map(double);
  Process.print(toString(sum(big)) + "\n");
};

twice<T>: (T => T, T) => T
twice = (f, x) => f(f(x));

double: (integer) => integer
double = n => n * 2;

sumTo: (integer, integer) => integer
sumTo = (n, total) => {
  if (n == 0) { return total; }
  return sumTo(n - 1, total + n);
};
```

```text
20
500000500000
14
```

`x |> f(a)` means `f(x, a)`. A function of one argument can be written `x => x * 2`.

## Choosing a value

`if (condition) then a else b` is an expression. Both sides have the same type, and it always has an `else`.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import map from pure module standard/list;
import join from pure module standard/string;

main: () => void uses Process
main = () => Process.print(join(map([-2, 0, 2], sign), " ") + "\n");

sign: (integer) => string
sign = (n) => if (n < 0) then "minus" else if (n == 0) then "zero" else "plus";
```

```text
minus zero plus
```

## Any number of arguments

`...` before the last parameter's type accepts any number of values, which arrive as a list. `...` also spreads a list into such a function.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import sum from pure module standard/list;
import toString from pure module standard/number;

main: () => void uses Process
main = () => {
  scores = [3, 5, 8];
  Process.print(toString(total(1, 2) + total() + total(...scores)) + "\n");
};

total: (...integer) => integer
total = (...values) => sum(values);
```

```text
19
```

## Records and unions

A record names its fields. A union is one of several cases, and `match` must cover all of them. A last arm `_` catches every case not named above it. Leave it out where you want the compiler to point at each `match` when a case is added. There are no literal patterns. A list is matched with `[]` and `[first, ...rest]`.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;
import emptyMap, get, set from pure module standard/map;

type Point: { x: integer, y: integer };

type Shape = Dot(Point) | Line(Point, Point);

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
```

```text
a line of width 9
2
36
```

## Checked types

`Integer<low, high>` is a whole number within bounds. The compiler works out what `+`, `-` and `*` on such numbers can give, and accepts a result that always fits.

Here the largest total is the largest price times the largest quantity. Raise a bound until it passes 100, the top of `Money`, and `total` no longer compiles.

<!-- vary: type Price: Integer<0, «20|30|10»>; -->
<!-- vary: type Quantity: Integer<0, «5|3»>; -->
```typescript
shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;

type Price: Integer<0, 20>;
type Quantity: Integer<0, 5>;
type Money: Integer<0, 100>;

main: () => void uses Process
main = () => Process.print(toString(total(9, 3)) + "\n");

total: (Price, Quantity) => Money
total = (price, quantity) => price * quantity;
```

```text
27
```

A `where` type is an existing type plus a check it has passed. For both kinds, `is` runs the check, and inside `if (name is T)` the name has that type.

<!-- vary: total(«20|7|21», 5) -->
<!-- vary: describe("«abc123|cd34»") -->
```typescript
shell module main exports main;

import Process from shell module standard/system;
import length from pure module standard/list;
import toString from pure module standard/number;

type Price: Integer<0, 20>;
type Quantity: Integer<0, 5>;
type Money: Integer<0, 100>;

type Code: string where short;

main: () => void uses Process
main = () => {
  Process.print(toString(total(20, 5)) + "\n");
  Process.print(describe("ab12") + " " + describe("abc123") + "\n");
};

total: (Price, Quantity) => Money
total = (price, quantity) => price * quantity;

describe: (string) => string
describe = (raw) => {
  if (raw is Code) { return shout(raw); }
  return "too long";
};

shout: (Code) => string
shout = (code) => code + "!";

short: (string) => boolean
short = (text) => length(text) <= 4;
```

```text
100
ab12! too long
```

A checked value works wherever its base type does, and arithmetic or joining gives the base type again. A constant out of bounds does not compile:

<!-- vary: start = «101|100»; -->
```typescript
shell module main exports main;

type Money: Integer<0, 100>;

main: () => void
main = () => {};

start: Money
start = 101;   // error: expected Integer<0, 100>
```

## Reading JSON

`decode<T>(text)` reads JSON as a `T`. It gives `Valid(value)`, or `Invalid(problems)` with one line for everything that is wrong. It checks ranges and runs `where` checks.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import join from pure module standard/string;
import decode from pure module standard/json;

type Title: string where notEmpty;
type Book: { id: Integer<1, 99>, title: Title };

main: () => void uses Process
main = () => {
  show("[{\"id\": 3, \"title\": \"Emma\"}]");
  show("[{\"id\": 300, \"title\": \"\"}, {\"id\": 4}]");
};

show: (string) => void uses Process
show = (text) => match decode<List<Book>>(text) {
  Valid(books) then Process.print(books[0].title + "\n")
  Invalid(problems) then Process.print(join(problems, "\n") + "\n")
};

notEmpty: (string) => boolean
notEmpty = (text) => text != "";
```

```text
Emma
[0].id: has to be from 1 to 99
[0].title: does not pass notEmpty
[1].title: is missing
```

`T` can be `integer`, `number`, `single`, `boolean`, `string`, a list, a record, or a checked type made from these. A record is read from an object, and fields that `T` lacks are ignored. Unions, maps and `Option` cannot be read yet.

## Writing JSON

`encode(value)` writes a value as JSON text, for the same types `decode` reads. The fields of a record come out in alphabetical order. A `number` or `single` that is infinite or not a number is written as `null`.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import encode from pure module standard/json;

type Book: { id: integer, title: string };

main: () => void uses Process
main = () => Process.print(encode([{ id: 3, title: "Emma" }]) + "\n");
```

```text
[{"id":3,"title":"Emma"}]
```
