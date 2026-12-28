# Trellis language reference (draft)

Dec 28, 2026 · @Scott

## Overview and principles

Trellis is a small, strict, immutable functional language where control flow is programmed with effect handlers. Nothing here is built yet, and the syntax is a proposal.

The guiding principle is that everything that happens is findable. The compiler may insert work, as long as you control what it inserts and can ask where and why. Its job is mostly translation and insertion. Memory adds five more specific principles, listed in its section.

**The core trade-off:** LLMs can write verbose code quickly but struggle to get it right. Trellis accepts code that may look ugly to a person if it makes the correct program the easy one to write.

- State and other side effects are explicit.
- Each module says whether it is pure, holds state or touches effects, and each operation says what its caller can expect.
- Where possible, a mistake is a compile error.
- Code that can be tested exhaustively should be easy to keep isolated.
- Code that needs a tool such as TLA+ to verify should have a simple shape.

The last two are aims that the design does not meet yet. Keywords and library names are spelled out in full for the same reason: `mutation`, `mutable`, `external`, `Pointer`.

Three bets shape the design:

1. **Effects are how control is programmed.** Errors and generators are libraries built on handlers. The one other feature is [tasks](#tasks), which run on several cores and so need the runtime.
2. **Continuations are one-shot.** A handler resumes at most once, which keeps the runtime and memory management simple.
3. **The compiler writes textual LLVM IR.** The compiler itself would be in Rust, with no LLVM bindings to keep in step.

## A tour

Three small steps show most of the language. Start with a function. Its type goes on one line and its definition on the next.

```typescript
pure module hello exports { main };

main: () => number
main = () => double(21);   // 42

double: (number) => number
double = (n) => n * 2;
```

Next, describe data as a choice between cases, and use `match` to handle each one.

```typescript
type Shape = Circle(number) | Square(number);

area: (Shape) => number
area = (shape) => match shape {
  Circle(radius) then 3.14 * radius * radius
  Square(side)   then side * side
};
```

Finally, a function can ask for something without deciding how it happens. That request is an effect.

```typescript
effect Log { mutation log: (number) => void; }

quiet: () => number
quiet = () => {
  try {
    return noisyDouble(21);   // 42, and nothing is logged
  } handle {
    on Log.log do (n) => resume();
  }
};

noisyDouble: (number) => number uses Log
noisyDouble = (n) => {
  Log.log(n);
  return n * 2;
};
```

## Values and bindings

Every program is built from values: numbers, text, records, lists. A binding gives a value a name. Values never change, and names change only when you say so.

### Binding a name

`=` binds a name once. Binding it again is an error, which catches accidental reuse.

```typescript
pure module greeting exports { main };

limit = 10;   // visible to the whole module

main: () => number
main = () => {
  doubled = limit * 2;   // visible to the end of this block
  return doubled + 1;    // 21
};
```

### Names that change

Declare a name with `mutable` when it needs to be assigned again.

```typescript
pure module squares exports { sumOfSquares };

sumOfSquares: (number, number) => number
sumOfSquares = (a, b) => {
  mutable total = a * a;
  total = total + b * b;
  return total;
};
```

`mutable` changes which value a name holds. The value itself never changes. The rules are:

1. Only the declaring function assigns it, including from handler clauses written inside that function.
2. Passing it to a function, or capturing it in a lambda, gives a copy of the current value.
3. A function that uses `mutable` is still pure from outside, so nothing shows in `uses`.
4. A clause that touches a `mutable` cannot let `resume` leave the function.
5. Binding a local again without `mutable` is an error, so `x = 5` is never ambiguous. A local may hide a name that belongs to the whole module.

### Holding a value to the end of a block

A value is normally released after its last use. `using` holds it until the block ends, which matters for things like files and locks. The Memory page explains release.

## Functions

A function has two lines: its type, then its definition. The definition is always an arrow function, so there is no separate declaration syntax to learn.

### Short and block bodies

A body is either one expression or a block. A block that produces a value needs `return`.

```typescript
pure module shapes exports { square, clampedSquare };

square: (number) => number
square = (n) => n * n;

clampedSquare: (number) => number
clampedSquare = (n) => {
  result = square(n);
  if (result > 100) { return 100; }
  return result;
};
```

### Functions as values

A function can be passed in, returned, or written in place without a name. A function written in place can read the names around it.

```typescript
pure module adders exports { main };

main: () => number
main = () => {
  addThree = makeAdder(3);
  return twice(addThree, 10);   // 16
};

makeAdder: (number) => (number => number)
makeAdder = (amount) => (n) => n + amount;

twice<T>: (T => T, T) => T
twice = (f, value) => f(f(value));
```

`<T>` makes `twice` generic: it works for any type, as long as the function and the value agree.

### Any number of arguments

Put `...` before the last parameter’s type to accept any number of values. Inside the function they arrive as a `List`. At the definition and the call, `...` also collects and spreads them.

```typescript
pure module totals exports { total, main };

import { length } from pure module standard/list;

main: () => number
main = () => {
  scores = [3, 5, 8];
  return total(1, 2) + total() + total(...scores);   // 3 + 0 + 16 = 19
};

total: (...number) => number
total = (...values) => sumFrom(values, 0);

sumFrom: (List<number>, number) => number
sumFrom = (values, index) => {
  if (index == length(values)) { return 0; }
  return values[index] + sumFrom(values, index + 1);
};
```

Only the last parameter can be written this way, so fixed ones come first, as in `(string, ...number) => void`. All the collected values share one type.

### Pipes

`x |> f(y)` means `f(x, y)`, so a chain of calls reads in the order it happens.

```typescript
pure module pipes exports { main };

main: () => number
main = () => 1 |> add(3) |> add(5);   // add(add(1, 3), 5) is 9

add: (number, number) => number
add = (a, b) => a + b;
```

### Effects in a function’s type

A function type says what the function takes, what it gives back, and which effects it needs. No `uses` means it is pure. Several effects go in braces, as in `uses {Log, Fail}`.

```typescript
shell module noisy exports { Log, announce, apply };

effect Log { mutation log: (string) => void; }

announce: (string) => void uses Log
announce = (message) => {
  Log.log(message);
  Log.log(message);
};

// E stands for whatever effects f uses
apply<A, B, E>: (A => B uses E, A) => B uses E
apply = (f, value) => f(value);
```

## Control flow

There are three ways to choose what happens next: `if`, `match` and calling a function again. Effects are a fourth, and have their own page.

### `if`

```typescript
pure module bounds exports { clamp };

clamp: (number, number) => number
clamp = (n, limit) => {
  if (n > limit) {
    return limit;
  } else {
    return n;
  }
};
```

### `match`

`match` picks an arm by the shape of a value and names the parts it finds. Each arm reads “this case `then` that”. The arms must cover every case, so adding a case to a type shows you every place to update. Patterns can be nested, as in `Pair(Some(a), _)`. `_` means anything, and is allowed only inside another pattern.

```typescript
pure module robot exports { distance };

type Command = Wait | Forward(number) | Jump(number, number);

distance: (Command) => number
distance = (command) => match command {
  Wait             then 0
  Forward(metres)  then metres
  Jump(up, along)  then along
};
```

An arm can be a block when there are several steps to run.

### Repetition

There are no loops. A function calls itself, and carries what it has so far in an argument. A call whose result is returned as it is, a tail call, is guaranteed not to grow the stack. A call inside `try` or a `using` block is not one.

```typescript
pure module counting exports { main };

main: () => number
main = () => countDown(4, 0);   // 10

countDown: (number, number) => number
countDown = (n, total) => {
  if (n == 0) { return total; }
  return countDown(n - 1, total + n);
};
```

### Choosing a value

`if (condition) then a else b` is an expression that gives `a` or `b`, which have the same type. It needs both sides.

```typescript
pure module signs exports { sign };

sign: (integer) => string
sign = (n) => if (n < 0) then "minus" else if (n == 0) then "zero" else "plus";
```

## Modules

Each file is a module. Its first line says its role, names it and lists everything it offers, so you can tell what a file is for before reading the rest.

```typescript
pure module geometry exports { Shape, Circle, Square, area };

type Shape = Circle(number) | Square(number);

pi = 3.14159;   // not exported, so private

area: (Shape) => number
area = (shape) => match shape {
  Circle(radius) then pi * radius * radius
  Square(side)   then side * side
};
```

Another module imports the names it wants. A union’s cases are names too, and are exported like anything else. Importing the union brings the cases its module exports, so importing `Shape` also brings `Square`.

```typescript
pure module floor exports { main };

import { Shape, Square, area } from pure module geometry;

main: () => number
main = () => area(Square(3));   // 9
```

### Module roles

| Role | Holds | May import |
| --- | --- | --- |
| `pure module` | functions and types | pure modules |
| `state module` | a program’s states and its `step` functions | pure and state modules |
| `shell module` | anything that exports, or lets out, the use of an effect | any module |

- A pure or state module may use effects inside, as long as it handles them itself. Nothing it exports uses one, much as a `mutable` is invisible from outside. Its functions can also pass through the effects of a function given to them, as `map` does with `E`.
- `pure`, `state` and `shell` are special only before `module`, so `state` is still an ordinary name.

This keeps decisions in code that can be tested without a world around it.

### Other rules

- There is one module per file.
- Definitions can be used before they appear, so lay a file out from most to least important:
  1. the module line and imports
  2. types, effects and constants
  3. the entry point, such as `main`
  4. the other exported functions
  5. helpers, roughly in the order they are called
- A name left out of `exports` is private.
- Types, functions and effects are all exported the same way.
- A module name can have a path, as in `native/memory`.
- An import names the role of the module it takes from, as in `from pure module geometry`.
- No function is available without an import. The ones that come with Trellis are in the modules `standard/list`, `standard/string`, `standard/number`, `standard/map`, `standard/json`, `standard/task`, `standard/race` and `standard/system`, and on the web `standard/html` and `standard/browser`. No other module can have a name that starts with `standard/`. Types such as `List`, `Map` and `Option`, and their cases, need no import.

## Types

Types are written on top-level functions and inferred inside them. There is no `any`, `null` or `undefined`.

| Type | For |
| --- | --- |
| `number`, `boolean`, `string` | single values |
| records | named fields that travel together |
| unions | a choice between cases |
| `List<T>` | values in order |
| function types | code passed as a value |
| `void`, `never` | what a call gives back when there is nothing |
| `Pointer<T>`, `Reference<h, T>` | memory, mostly hidden from ordinary code |

### `number`

A 64-bit floating point number. It works with `+` `-` `*` `/` and the comparisons `==` `!=` `<` `<=` `>` `>=`.

```typescript
pure module temperature exports { toFahrenheit };

toFahrenheit: (number) => number
toFahrenheit = (celsius) => celsius * 9 / 5 + 32;
```

### `integer`

A 64-bit signed whole number, used for counts and positions. A literal without a decimal point is a `number` where one is expected, including by how the value is used later in the same function, and is an `integer` otherwise. The two never mix on their own: use `toNumber` or `truncate`. Division drops the remainder, which `%` gives.

```typescript
pure module pages exports { pagesFor };

pagesFor: (integer, integer) => integer
pagesFor = (items, perPage) => (items + perPage - 1) / perPage;
```

### `boolean`

`true` or `false`, combined with `&&`, `||` and `!`.

```typescript
pure module access exports { mayEnter };

mayEnter: (boolean, boolean) => boolean
mayEnter = (hasTicket, isBanned) => hasTicket && !isBanned;
```

### `string`

Text in double quotes. Strings are compared with `==` and `!=` and joined with `+`. `length(s)`, `byteAt(s, i)`, `slice(s, from, to)`, `join(list, separator)` come from `standard/string`, and `toString(value)` from `standard/number`.

A template is text in backticks, which may run over lines. `${value}` puts a `string`, `integer`, `number` or `boolean` into it. In a template `\`` and `\$` are a backtick and a dollar sign, beside the escapes a string has.

`split`, `find`, `replace`, `startsWith`, `endsWith`, `trim`, `toLower`, `toUpper` and `parseInteger` work on text, and are in `standard/string` too. `encode(value)` and `decode`, from `standard/json`, write and read JSON.

```typescript
pure module answers exports { isYes };

isYes: (string) => boolean
isYes = (answer) => answer == "yes";
```

### Records

A record groups named fields. Read a field with a dot. To “change” one, build a new record. `{ ...point, x: 1 }` copies `point` with one field replaced.

```typescript
pure module points exports { main };

main: () => number
main = () => {
  start = { x: 0, y: 5 };
  moved = shiftRight(start);
  return moved.x + start.x;   // 1 + 0, because start is unchanged
};

shiftRight: ({ x: number, y: number }) => { x: number, y: number }
shiftRight = (point) => {
  return { ...point, x: point.x + 1 };
};
```

### Unions

A union lists the cases a value can be. Each case is a constructor and may carry values. `match` is how you find out which one you have. Where no case carries values, `==` and `!=` work too.

```typescript
pure module tree exports { main };

type Tree = Leaf | Branch(Tree, number, Tree);

main: () => number
main = () => total(Branch(Branch(Leaf, 1, Leaf), 2, Leaf));   // 3

total: (Tree) => number
total = (tree) => match tree {
  Leaf                       then 0
  Branch(left, value, right) then total(left) + value + total(right)
};
```

A union can be generic. These two replace `null` and exceptions.

```typescript
pure module maybe exports { Maybe, Result, orElse };

type Maybe<T> = Nothing | Just(T);    // a value that may be missing
type Result<T> = Ok(T) | Err(string); // a value or a reason it failed

orElse<T>: (Maybe<T>, T) => T
orElse = (option, fallback) => match option {
  Nothing     then fallback
  Just(value) then value
};
```


### `List<T>`

Values of one type, in order. It is built in. The values sit side by side in memory, and positions count from 0.

```typescript
pure module scores exports { main };

import { sum, set } from pure module standard/list;

main: () => number
main = () => {
  scores = [3, 5, 8];
  raised = set(scores, 0, 4);        // [4, 5, 8]
  return sum(raised) - scores[0];    // 17 - 3 = 14
};
```

`match` takes a list apart. `[]` is the empty list, and `[head, ...tail]` names the first value and the rest. The same `...` builds a new list, as in `[...queue, job]`.

```typescript
pure module lengths exports { total };

import { length } from pure module standard/list;

total: (List<List<number>>) => integer
total = (lists) => match lists {
  []              then 0
  [head, ...tail] then length(head) + total(tail)
};
```

| Operation | Gives |
| --- | --- |
| `[a, b, c]` | a list of those values |
| `list[index]` | the value at `index` |
| `[x, ...list]`, `[...list, x]` | a new list with `x` at the front or the end |
| `length(list)` | how many values there are |
| `set(list, index, value)` | the list with one value replaced |
| `map(list, f)` | `f` applied to each value |
| `filter(list, keep)` | the values that pass `keep` |
| `fold(list, start, f)` | the values combined from left to right |
| `sum(list)` | the total of a list of numbers |
| `contains(list, value)` | whether `value` is in it |
| `all(list, test)` | whether every value passes `test` |

`map`, `filter`, `fold` and `all` carry the effects of the function you pass in. A pipeline reads in the order it happens:

```typescript
pure module pipeline exports { main };

import { sum, map, filter } from pure module standard/list;

main: () => number
main = () =>
  [1, 2, 3, 4]
    |> filter((n) => n > 2)
    |> map((n) => n * 10)
    |> sum;   // 30 + 40 = 70
```

Changing a list, or adding to its end, happens in place when nothing else holds it, and copies it otherwise. Adding to the front always copies. Taking `tail` does not.

### `Map<K, V>` and `Option<T>`

A `Map` looks values up by an `integer` or `string` key. `get` returns an `Option<V>`, which is `None` or `Some(value)`. Both types are built in.

```typescript
pure module ages exports { ageOf };

import { get } from pure module standard/map;

ageOf: (Map<string, integer>, string) => integer
ageOf = (ages, name) => match get(ages, name) {
  Some(age) then age
  None      then 0
};
```

The operations are `emptyMap()`, `get`, `set(map, key, value)`, `remove(map, key)` and `keys(map)`, which gives the keys in sorted order.

### Function types

`(A, B) => C` is a function taking an `A` and a `B` and giving a `C`. Effects follow with `uses`.

| Type | Means |
| --- | --- |
| `(number) => number` | pure, one argument |
| `() => void uses Log` | no arguments, logs, gives nothing back |
| `(number) => (number => number)` | gives back another function |

### Functions that run once

`once () => number` is a function that may be called at most one time. `resume` always has a `once` type, because calling it uses up the paused code.

```typescript
pure module later exports { main };

main: () => number
main = () => {
  answer = () => 42;
  return runIt(answer) + runIt(answer);   // 84: answer is an ordinary function
};

runIt: (once () => number) => number
runIt = (action) => action();
```

The compiler rejects a second call:

```typescript
runTwice: (once () => number) => number
runTwice = (action) => action() + action();   // error: action is already used
```

- A `once` value can be called, handed on, or dropped. Dropping it unwinds the paused code.
- Passing or storing it hands it over, so the old name cannot be used again. It is never copied.
- A value that holds one, such as a list of paused tasks, cannot be copied either. The compiler works this out, so you do not mark it.
- An ordinary function can be used where a `once` function is expected, but not the other way round.

### `void` and `never`

`void` means a call finishes but has no value to give. `never` means it does not come back, which is the result of a `final` operation.

```typescript
shell module checks exports { Fail, positive };

effect Fail { final fail: (string) => never; }

positive: (number) => number uses Fail
positive = (n) => {
  if (n <= 0) { return Fail.fail("not positive"); }
  return n;
};
```

### Naming a type

`type` has two forms. With `=` it creates a new union and its cases. With `:` it gives a name to a shape that already exists, such as a record or a function type. The name and the shape can be used interchangeably.

```typescript
pure module named exports { Point, Transform, shift };

type Point: { x: number, y: number };
type Transform: (Point) => Point;

shift: (number) => Transform
shift = (distance) => (point) => {
  return { x: point.x + distance, y: point.y };
};
```

### Checked types

A `where` type is an existing type plus a check it has passed.

```typescript
shell module signup exports { Email, hasAt, Mail, subscribe };

type Email: string where hasAt;

effect Mail { mutation send: (Email) => Reply<Ack>; }

// body left out: string operations are not designed yet
hasAt: (string) => boolean

subscribe: (string) => void uses Mail
subscribe = (raw) => {
  if (raw is Email) { welcome(raw); }   // raw is an Email inside this branch
};

welcome: (Email) => void uses Mail
welcome = (email) => match Mail.send(email) {
  Answered(ack) then {}
  Unknown       then {}
};
```

- **The check is the only way in.** A plain `string` passed to `welcome` does not compile. A constant written in the code is checked when it compiles.
- **The check is a pure function** that returns `boolean`.
- **A checked value still works as its base type.** An `Email` can go anywhere a `string` can.
- **Nothing is proved.** The compiler only remembers which check passed. Join two emails and the result is a `string` again.
- **Records can have checks too,** such as a date range whose start must come before its end.

#### Reading data from outside

`decode<T>` turns JSON text into a `T`. The compiler writes it from the type: it checks each field's shape, runs each `where`, and collects every failure.

```typescript
// added to module signup. Decoded<T> is built in: Valid(T) | Invalid(List<string>)
type Signup: { email: Email, age: Integer<13, 120> };

read: (string) => Decoded<Signup>
read = (text) => decode<Signup>(text);
```

The text has to match the type's shape. For different field names or formats, decode into a type that matches what was sent, then convert it with an ordinary function. A JSON array decodes to a `List<T>`.

### Generics

A generic type or function works for any type. Name the type parameters in `<...>` right after its name. They are filled in from how it is used, so calls never spell them out.

```typescript
pure module pairs exports { main };

type Pair<A, B> = Both(A, B);

main: () => Pair<string, number>
main = () => swap(Both(1, "one"));   // Both("one", 1)

swap<A, B>: (Pair<A, B>) => Pair<B, A>
swap = (pair) => match pair {
  Both(first, second) then Both(second, first)
};
```

A parameter can also stand for a set of effects. By convention it is called `E`. Here `applyTwice` is pure when `step` is pure, and logs when `step` logs.

```typescript
pure module repeats exports { applyTwice };

applyTwice<T, E>: (T => T uses E, T) => T uses E
applyTwice = (step, value) => step(step(value));
```

A type can take an effect parameter too. `Step<E>`, from the task scheduler, holds a paused function that still `uses E`, so whoever resumes it knows what has to be handled. A `Step<Log>` is a task that may still log.

```typescript
type Step<E> = Done | Paused(once () => Step<E> uses E);
```

Inside a generic function, a `T` can be passed on, stored and returned, but not added or compared, because nothing is known about it. There is no way yet to require that a type supports an operation.

A function type with one argument can drop its brackets when it sits inside another type, as in `T => T`.

### `Pointer<T>` and `Reference<h, T>`

`Pointer<T>` is a raw address. Only `trusted` code can use it, as the Native code page shows. `Reference<h, T>` is a shared mutable cell owned by a heap, and is only declared so far.

## Effects

An effect is a named set of operations. A function that calls one says so with `uses`, and a caller further out decides what it does. Each operation has a kind, which says what the caller can expect.

| Kind | What the caller can expect | Examples |
| --- | --- | --- |
| `query` | one answer, and calling it changes nothing | load, read the clock |
| `mutation` | one answer, and something changed | save, charge, log |
| `pause` | other code runs before you continue | yield, a generator’s emit |
| `final` | you never continue | fail, stop early, redirect |

A handler clause is given `resume`, a reserved word that stands for the paused code. Calling it hands the answer back to the code that asked. The result of the clause itself becomes the result of the whole `try` block.

### `query`: ask without changing anything

A `query` gives one answer and changes nothing, so it is safe to ask again. It may still answer differently each time, as a clock does.

```typescript
effect Configuration { query maximumScore: () => number; }

main: () => number
main = () => {
  try {
    return capped(120);   // 100
  } handle {
    on Configuration.maximumScore do () => resume(100);
  }
};

capped: (number) => number uses Configuration
capped = (n) => {
  if (n > Configuration.maximumScore()) { return Configuration.maximumScore(); }
  return n;
};
```

Every path through the clause calls `resume`, or stores it to answer later.

### `mutation`: change something

A `mutation` gives one answer and changes something, so asking twice may do it twice.

```typescript
effect Audit { mutation record: (string) => void; }

main: () => number
main = () => {
  mutable entries = 0;
  try {
    left = withdraw(100, 30);
    return left + entries;   // 70 + 1
  } handle {
    on Audit.record do (note) => {
      entries = entries + 1;
      return resume();
    };
  }
};

withdraw: (number, number) => number uses Audit
withdraw = (balance, amount) => {
  Audit.record("withdrawal");
  return balance - amount;
};
```

As with a `query`, the clause calls or stores `resume` on every path. A clause can also do more work after `resume` returns, such as committing a transaction.

#### Replies that can be lost

A `mutation` whose reply can be lost, such as charging a card, returns `Reply<T>`, which is `Answered(T)` or `Unknown`. You choose this when you declare the operation. The compiler cannot yet tell which effects reach outside the program.

```typescript
shell module billing exports { Outcome, Paid, Declined, Payments, Mail, Counter, buy };

type Outcome = Paid | Declined;

// the reply carries data: it may be lost on the way back
effect Payments { mutation charge: (number) => Reply<Outcome>; }

// nothing to send back, but you still need to know it arrived
effect Mail { mutation send: (string) => Reply<Ack>; }

// stays inside the program, so no reply can be lost
effect Counter { mutation increment: () => void; }

buy: (number) => string uses {Payments, Mail, Counter}
buy = (amount) => match Payments.charge(amount) {
  Answered(outcome) then afterCharge(outcome)
  Unknown           then "check your statement before trying again"
};

afterCharge: (Outcome) => string uses {Mail, Counter}
afterCharge = (outcome) => match outcome {
  Paid     then receipt()
  Declined then "card declined"
};

receipt: () => string uses {Mail, Counter}
receipt = () => {
  Counter.increment();
  return match Mail.send("your receipt") {
    Answered(ack) then "paid"
    Unknown       then "paid, but the receipt may not have been sent"
  };
};
```

`Declined` and `Unknown` mean different things. `Declined` is an answer: the charge did not happen. `Unknown` means it may or may not have, so charging again could take the money twice.

A test handler decides what the caller sees, including a lost reply:

```typescript
// added to module billing
lostReply: (number) => string uses {Mail, Counter}
lostReply = (amount) => {
  try {
    return buy(amount);   // "check your statement before trying again"
  } handle {
    on Payments.charge do (value) => resume(Unknown);
  }
};
```

### `pause`: others run first

```typescript
effect Yield { pause yield: () => void; }
```

The handler holds `resume` and calls it after other code has run, or drops it to cancel. Anything you read before a pause may be out of date afterwards. The task scheduler example is built on this.

### `final`: stop here

The code that asked never continues, so the clause is given no `resume`.

```typescript
effect Fail { final fail: (string) => never; }

main: () => number
main = () => {
  try {
    return half(-8);   // 0
  } handle {
    on Fail.fail do (message) => 0;
  }
};

half: (number) => number uses Fail
half = (n) => {
  if (n < 0) { return Fail.fail("negative"); }
  return n / 2;
};
```

### When you might not continue

No kind means “maybe”. Write it in two visible steps: ask what to do, then stop with a `final` operation.

```typescript
type Fallback = Use(number) | GiveUp;

effect Division { query byZero: (number) => Fallback; }
effect Fail { final fail: (string) => never; }

divide: (number, number) => number uses {Division, Fail}
divide = (a, b) => {
  if (b == 0) { return settle(Division.byZero(a)); }
  return a / b;
};

settle: (Fallback) => number uses Fail
settle = (fallback) => match fallback {
  Use(value) then value
  GiveUp     then Fail.fail("divided by zero")
};
```

### Passing effects through

A function that takes another function can pass its effects on. Here `E` stands for whatever `f` uses.

```typescript
apply<A, B, E>: (A => B uses E, A) => B uses E
apply = (f, a) => f(a);
```

### Rules

- An operation is always called with its effect’s name, as in Yield.yield(), so you can see where it comes from.
- Each clause is written `on Effect.operation do function`. `on` marks code that something else calls.
- A `match` arm says `then`, and a handler clause says `do`. `=>` makes a function.
- One `handle` block can cover several effects. If it handles any operation of an effect, it handles all of them.
- `resume` exists only inside `query`, `mutation` and `pause` clauses. It has a once type and can be passed on as a value.
- `resume` is a value you own. Letting go of it unwinds the paused code, which only a `pause` clause may do.
- A handler applies to the code written inside its `try` block, so a callback cannot be captured by an unrelated handler in between.

[Koka](https://www.microsoft.com/en-us/research/?p=769738) names its operations by how the handler behaves. Trellis names them by what the caller sees. One-shot `resume` rules out backtracking search, and in return a paused computation is never copied.

## Tasks

`spawn` starts a task, and `await` waits for its value.

```typescript
pure module totals exports { both };

import { await } from pure module standard/task;

sumTo: (integer, integer) => integer
sumTo = (n, total) => if (n == 0) then total else sumTo(n - 1, total + n);

both: () => integer
both = () => {
  small = spawn sumTo(1000, 0);
  large = spawn sumTo(1000000, 0);
  return await(small) + await(large);
};
```

| Construct | Meaning |
| --- | --- |
| `spawn call` | starts a task and gives a `Task`, a `once` value |
| `await(task)` | the task's value |
| `awaitAll(tasks)` | the values of a list of tasks, in its order |
| `parallelMap(list, f)` | `map`, with the items shared among the cores |
| `race(tasks)` | the value of the first task to end. It `uses Concurrent`. |

A program does the same things in the same order however many threads run it, unless it uses `race`.

- Values never change, so tasks share them without locks.
- A task that is dropped is cancelled, as dropping `resume` cancels paused code. What it had still to do outside itself never happens. A `spawn` whose task nothing keeps does not compile.
- A task's effects are its function's effects. An operation whose handler is outside the task is performed by whoever awaits the task, at the `await`. Handlers need no locks, and a test fakes what a task talks to as it would for any call.
- A `final` operation unwinds from the `await`, and the tasks dropped on the way are cancelled. Of several failures, the first to be awaited wins.
- A task cannot give back a `once` value.

`race` is in the shell module `standard/race`, because timing changes what it gives. It asks `Concurrent.winner` how many tasks there are and which wins: `-1`, the answer without a handler, lets them run for it, and a test's handler names one. While they run, what they ask for is performed as they ask.

Nothing else depends on timing, so `uses` says nothing about other tasks.

### Proposed: timers and channels

Timers and channels are not built. They too would say `uses Concurrent`. They would also let tasks overlap their waiting for input and output, which needs a task to perform external operations itself.

## Worked example: handling errors

There are no exceptions built in. An error is either a value you return or an effect you call, and this example uses both. It adds up a list of sensor readings, where a negative reading is a problem.

First, two small modules. `Result` is plain data, so it lives in a pure module. `attempt` turns a `final` effect back into an ordinary value, so it lives in a shell module.

```typescript
pure module result exports { Result, Ok, Err };

type Result<T> = Ok(T) | Err(string);
```

```typescript
shell module errors exports { Fail, attempt };

import { Result, Ok, Err } from pure module result;

effect Fail { final fail: (string) => never; }

attempt<A>: (() => A uses Fail) => Result<A>
attempt = (action) => {
  try {
    return Ok(action());
  } handle {
    on Fail.fail do (message) => Err(message);
  }
};
```

The program then treats bad readings in two ways: stop at the first one, or let a handler decide.

```typescript
shell module readings exports { main };

import { Result, Ok, Err } from pure module result;
import { Fail, attempt } from shell module errors;
import { sum, map } from pure module standard/list;

// tolerant: ask what to use instead
type Repair = Use(number) | GiveUp;

effect BadReading { query badReading: (number) => Repair; }

main: () => Result<number>
main = () => {
  readings = [5, -0.5, 3];
  strict = attempt(() => strictTotal(readings));   // Err("negative reading")
  return tolerantTotal(readings);                  // Ok(8)
};

strictTotal: (List<number>) => number uses Fail
strictTotal = (readings) => readings |> map(nonNegative) |> sum;

// strict: any negative reading is fatal
nonNegative: (number) => number uses Fail
nonNegative = (n) => {
  if (n < 0) { return Fail.fail("negative reading"); }
  return n;
};

tolerantTotal: (List<number>) => Result<number>
tolerantTotal = (readings) => {
  try {
    return Ok(readings |> map(repair) |> sum);
  } handle {
    on BadReading.badReading do (n) => resume(policy(n));
    on Fail.fail do (message) => Err(message);
  }
};

repair: (number) => number uses {BadReading, Fail}
repair = (n) => {
  if (n < 0) { return applyRepair(BadReading.badReading(n)); }
  return n;
};

applyRepair: (Repair) => number uses Fail
applyRepair = (decision) => match decision {
  Use(value) then value
  GiveUp     then Fail.fail("sensor fault")
};

policy: (number) => Repair
policy = (n) => {
  if (n > -1) { return Use(0); }   // barely below zero: count it as 0
  return GiveUp;                   // far below
};
```

The three tools differ in who decides what happens next:

- A `Result` value hands the decision to the caller, who has to `match` on it.
- A `final` effect skips straight to the handler, so the code in between has no error plumbing.
- A `query` lets the handler supply the policy, while `repair` stays unaware of it. Giving up is a visible `final` call.

## Worked example: managing state

State can be passed along as a value, or held in a `mutable` that a handler reads and writes. This example keeps an account balance both ways.

The plain way is a function from the old state and an event to the new state. `fold` runs it over a list of events.

```typescript
state module account exports { Event, Deposit, Withdraw, step, history, main };

import { fold } from pure module standard/list;

type Event = Deposit(number) | Withdraw(number);

main: () => number
main = () => fold(history(), 0, step);   // 70

history: () => List<Event>
history = () => [Deposit(100), Withdraw(30), Withdraw(500)];

step: (number, Event) => number
step = (balance, event) => match event {
  Deposit(amount)  then balance + amount
  Withdraw(amount) then withdraw(balance, amount)
};

withdraw: (number, number) => number
withdraw = (balance, amount) => {
  if (amount > balance) { return balance; }   // refuse to overdraw
  return balance - amount;
};
```

The other way puts the balance behind an effect, so code can read and write it without taking it as an argument. The handler keeps it in a `mutable`.

```typescript
shell module state exports { State, stateful };

effect State {
  query get: () => number;
  mutation put: (number) => void;
}

stateful<A>: (number, () => A uses State) => A
stateful = (initial, action) => {
  mutable balance = initial;
  try {
    return action();
  } handle {
    on State.get do () => resume(balance);
    on State.put do (next) => {
      balance = next;
      return resume();
    };
  }
};
```

`get` is a `query` that answers with the current balance, and `put` is a `mutation` that replaces it.

```typescript
shell module ledger exports { main };

import { Event, step, history } from state module account;
import { State, stateful } from shell module state;

main: () => number
main = () => stateful(0, balanceAfter);   // 70

balanceAfter: () => number uses State
balanceAfter = () => {
  recordAll(history());
  return State.get();
};

recordAll: (List<Event>) => void uses State
recordAll = (events) => match events {
  []               then {}
  [event, ...rest] then { State.put(step(State.get(), event)); recordAll(rest); }
};
```

Both give the same answer and share `step`. Prefer the plain version when one function can see all the events. The effect earns its place when the reads and writes are spread across many functions.

## Worked example: a task scheduler

Tasks take turns by calling `yield`, all on one thread: the scheduler is an ordinary handler. For work on several cores see [Tasks](#tasks). A paused task is just its `resume`, kept as a value in a queue.

```typescript
shell module scheduler exports { Yield, Log, demo };

effect Yield { pause yield: () => void; }
effect Log { mutation log: (string) => void; }

// the work a task does
type Task<E>: () => void uses {Yield, E};

// Step has two cases, and this line creates both:
// Done (finished) and Paused (holding the rest of the work)
type Step<E> = Done | Paused(once () => Step<E> uses E);

demo: () => void uses Log
demo = () =>
  run([start(() => worker("a")), start(() => worker("b"))]);

// give each paused task a turn until none are left
run<E>: (List<Step<E>>) => void uses E
run = (queue) => match queue {
  []              then {}
  [step, ...rest] then match step {
    Done          then run(rest)
    Paused(work)  then run([...rest, work()])
  }
};

// run a task up to its first yield
start<E>: (Task<E>) => Step<E> uses E
start = (task) => {
  try {
    task();
    return Done;
  } handle {
    on Yield.yield do () => Paused(resume);
  }
};

worker: (string) => void uses {Yield, Log}
worker = (name) => {
  Log.log(name);
  Yield.yield();
  Log.log(name);
};

// logs a, b, a, b
```

The core works with what the language already has. `work()` runs a task to its next `yield` and hands back a new `Step`, so the scheduler needs no `mutable` state.

`Paused` holds a `once` function, so the compiler makes sure each paused task is resumed at most once and never sits in two queues.

The example also relies on two rules:

1. **Several effects go in braces,** as in `uses {Yield, E}`, so the list has a clear end.
2. **Long loops rely on tail calls.** `run` repeats by calling itself, and those calls do not grow the stack.

## Worked example: orders and payments

A customer pays for an order, and the reply from the payment provider may never arrive. It shows the three module roles and what a `mutation` asks of its caller.

### Prices

```typescript
pure module pricing exports { Price, Quantity, Money, total };

type Price: Integer<0, 20>;
type Quantity: Integer<0, 5>;
type Money: Integer<0, 100>;

total: (Price, Quantity) => Money
total = (price, quantity) => price * quantity;
```

### The life of an order

The whole life of an order is a `step` function with no effects.

```typescript
state module order exports {
  Order, Draft, Charging, Unsure, Paid, Cancelled,
  Event, Submit, Cancel, Approved, Declined, TimedOut, Found, Missing,
  start, step
};

type Order = Draft | Charging | Unsure | Paid | Cancelled;
type Event = Submit | Cancel | Approved | Declined | TimedOut | Found | Missing;

start: Order
start = Draft;

step: (Order, Event) => Order
step = (order, event) => match order {
  Draft     then fromDraft(event)
  Charging  then fromCharging(event)
  Unsure    then fromUnsure(event)
  Paid      then Paid
  Cancelled then Cancelled
};

fromDraft: (Event) => Order
fromDraft = (event) => match event {
  Submit   then Charging
  Cancel   then Cancelled
  Approved then Draft
  Declined then Draft
  TimedOut then Draft
  Found    then Draft
  Missing  then Draft
};

fromCharging: (Event) => Order
fromCharging = (event) => match event {
  Approved then Paid
  Declined then Draft
  TimedOut then Unsure     // the money may or may not have moved
  Submit   then Charging
  Cancel   then Charging
  Found    then Charging
  Missing  then Charging
};

fromUnsure: (Event) => Order
fromUnsure = (event) => match event {
  Found    then Paid
  Missing  then Draft
  Submit   then Unsure
  Cancel   then Unsure
  Approved then Unsure
  Declined then Unsure
  TimedOut then Unsure
};
```

### The checkout

```typescript
shell module checkout exports { OrderId, Outcome, Accepted, Refused, Store, Payments, Stop, checkout, recover };

import {
  Order, Draft, Charging, Unsure, Paid, Cancelled,
  Event, Submit, Cancel, Approved, Declined, TimedOut, Found, Missing,
  step
} from state module order;

import { Money } from pure module pricing;

type OrderId: Integer<1, 1>;
type Outcome = Accepted | Refused;

effect Store {
  query load: (OrderId) => Order;
  mutation claim: (OrderId) => Reply<boolean>;   // Draft to Charging, for one caller only
  mutation save: (OrderId, Order) => Reply<Ack>;
}

effect Payments {
  mutation charge: (OrderId, Money) => Reply<Outcome>;
  query wasCharged: (OrderId) => boolean;
}

effect Stop { final giveUp: (string) => never; }

checkout: (OrderId, Money) => void uses {Store, Payments, Stop}
checkout = (id, amount) => match Store.load(id) {
  Draft     then pay(id, amount)
  Unsure    then resolve(id)
  Charging  then {}
  Paid      then {}
  Cancelled then {}
};

// for a purchase that stopped part way
recover: (OrderId) => void uses {Store, Payments, Stop}
recover = (id) => match Store.load(id) {
  Charging then {
    saveOrStop(id, step(Charging, TimedOut));
    resolve(id);
  }
  Unsure    then resolve(id)
  Draft     then {}
  Paid      then {}
  Cancelled then {}
};

pay: (OrderId, Money) => void uses {Store, Payments, Stop}
pay = (id, amount) => match Store.claim(id) {
  Answered(won) then payIfWon(won, id, amount)
  Unknown       then Stop.giveUp("claim not confirmed")
};

payIfWon: (boolean, OrderId, Money) => void uses {Store, Payments, Stop}
payIfWon = (won, id, amount) => {
  if (won) { settle(id, Payments.charge(id, amount)); }
};

settle: (OrderId, Reply<Outcome>) => void uses {Store, Payments, Stop}
settle = (id, reply) => match reply {
  Answered(outcome) then saveOrStop(id, step(Charging, asEvent(outcome)))
  Unknown then {
    saveOrStop(id, step(Charging, TimedOut));
    resolve(id);
  }
};

// if a write is not confirmed, stop and leave it to recovery
saveOrStop: (OrderId, Order) => void uses {Store, Stop}
saveOrStop = (id, order) => match Store.save(id, order) {
  Answered(ack) then {}
  Unknown       then Stop.giveUp("save not confirmed")
};

asEvent: (Outcome) => Event
asEvent = (outcome) => match outcome {
  Accepted then Approved
  Refused  then Declined
};

resolve: (OrderId) => void uses {Store, Payments, Stop}
resolve = (id) => {
  found = lookedUp(Payments.wasCharged(id));
  saveOrStop(id, step(Unsure, found));
};

lookedUp: (boolean) => Event
lookedUp = (charged) => {
  if (charged) { return Found; }
  return Missing;
};
```

### What to notice

- **`claim` stops a double charge.** Loading the order, saving `Charging` and then charging would let two callers both see `Draft`.
- **A lost reply has its own state.** `Unsure` is left only by asking the provider what happened.
- **An unconfirmed write stops the task.** `recover` picks the order up later.
- **`recover` must not run beside a purchase.** It could mark the order `Draft` just before the money is taken. Something like a time limit on each claim is needed, and the language has no way to express it.

## Worked example: a web app

A search box for books, with a button to save one to a reading list. Replies can arrive late and in any order. Every input becomes an event, every output becomes a request, and one pure `update` function sits between them.

### The boundary

Text becomes a typed value only by passing a check.

```typescript
pure module books exports { BookId, Query, Title, Book, notEmpty };

type BookId: Integer<1, 2>;   // two books are enough to check with
type Query: string where notEmpty;
type Title: string where notEmpty;
type Book: { id: BookId, title: Title };

notEmpty: (string) => boolean
notEmpty = (text) => text != "";
```

The only way to get a `Query` is to pass `notEmpty`, so no module can send an empty search.

### All the decisions

```typescript
state module search exports {
  State, Search, Blank, Waiting, Shown, Broken,
  Event, Typed, Found, PressedSave, AddReplied,
  Request, Find, Add, Next, start, update, typedEvent
};

import { Result, Ok, Err } from pure module result;
import { BookId, Query, Book } from pure module books;
import { contains } from pure module standard/list;

type Search = Blank | Waiting(Query) | Shown(Query, List<Book>) | Broken(string);
type Saving = Idle | Sending(BookId);
type State: { search: Search, saved: List<BookId>, saving: Saving };

type Event = Typed(Result<Query>)
  | Found(Query, Result<List<Book>>)
  | PressedSave(BookId)
  | AddReplied(Reply<Result<BookId>>);

type Request = Find(Query) | Add(BookId);
type Next: { state: State, requests: List<Request> };

start: State
start = { search: Blank, saved: [], saving: Idle };

update: (State, Event) => Next
update = (state, event) => match event {
  Typed(result)       then typed(state, result)
  Found(asked, reply) then found(state, asked, reply)
  PressedSave(id)     then press(state, id)
  AddReplied(reply)   then added(state, reply)
};

// the screen hands over raw text
typedEvent: (string) => Event
typedEvent = (raw) => {
  if (raw is Query) { return Typed(Ok(raw)); }
  return Typed(Err("nothing to search for"));
};

typed: (State, Result<Query>) => Next
typed = (state, result) => match result {
  Ok(term) then { state: withSearch(state, Waiting(term)), requests: [Find(term)] }
  Err(why)  then stay(withSearch(state, Blank))
};

withSearch: (State, Search) => State
withSearch = (state, search) => {
  return { search: search, saved: state.saved, saving: state.saving };
};

stay: (State) => Next
stay = (state) => {
  return { state: state, requests: [] };
};

found: (State, Query, Result<List<Book>>) => Next
found = (state, asked, reply) => match state.search {
  Waiting(wanted)     then answer(state, wanted, asked, reply)
  Blank               then stay(state)
  Shown(term, books) then stay(state)
  Broken(why)         then stay(state)
};

answer: (State, Query, Query, Result<List<Book>>) => Next
answer = (state, wanted, asked, reply) => {
  if (asked != wanted) { return stay(state); }   // an old reply
  return show(state, asked, reply);
};

show: (State, Query, Result<List<Book>>) => Next
show = (state, asked, reply) => match reply {
  Ok(books) then stay(withSearch(state, Shown(asked, books)))
  Err(why)  then stay(withSearch(state, Broken(why)))
};

press: (State, BookId) => Next
press = (state, id) => match state.saving {
  Idle           then add(state, id)
  Sending(other) then stay(state)   // one save at a time
};

add: (State, BookId) => Next
add = (state, id) => {
  if (contains(state.saved, id)) { return stay(state); }
  return { state: withSaving(state, Sending(id)), requests: [Add(id)] };
};

withSaving: (State, Saving) => State
withSaving = (state, saving) => {
  return { search: state.search, saved: state.saved, saving: saving };
};

added: (State, Reply<Result<BookId>>) => Next
added = (state, reply) => match state.saving {
  Idle        then stay(state)
  Sending(id) then finish(state, id, reply)
};

finish: (State, BookId, Reply<Result<BookId>>) => Next
finish = (state, id, reply) => match reply {
  Answered(result) then record(state, id, result)
  Unknown          then stay(withSaving(state, Idle))   // it may or may not be saved
};

record: (State, BookId, Result<BookId>) => Next
record = (state, id, result) => match result {
  Ok(echo) then stay({ search: state.search, saved: [id, ...state.saved], saving: Idle })
  Err(why) then stay(withSaving(state, Idle))
};
```

### Talking to the server

```typescript
shell module web exports { Api, perform };

import { Event, Found, AddReplied, Request, Find, Add } from state module search;
import { BookId, Query, Book } from pure module books;
import { Result, Ok, Err } from pure module result;
import { decode } from pure module standard/json;

effect Api {
  query find: (Query) => Result<string>;
  mutation add: (BookId) => Reply<Result<BookId>>;
}

perform: (Request) => Event uses Api
perform = (request) => match request {
  Find(term) then Found(term, fromServer(Api.find(term)))
  Add(id)     then AddReplied(Api.add(id))
};

fromServer: (Result<string>) => Result<List<Book>>
fromServer = (reply) => match reply {
  Ok(text) then readBooks(decode<List<Book>>(text))
  Err(why) then Err(why)
};

readBooks: (Decoded<List<Book>>) => Result<List<Book>>
readBooks = (decoded) => match decoded {
  Valid(books)      then Ok(books)
  Invalid(problems) then Err("the server sent something unexpected")
};
```

The loop that draws the screen, runs requests side by side and feeds events to `update` would come with the runtime. It is not written in Trellis here.

### What to notice

- **Replies say what they answer.** `Found` carries its query back, so an old reply can be ignored. Nothing in the language makes you compare it.
- **The server’s reply is read with `decode`,** which checks every book in it.
- **An unknown save counts as failed.** That is safe only because the server keeps a set of books, so saving twice changes nothing.

## Trial: checking

How Trellis could verify code. `check`, `model module` and running tasks side by side are not part of the language, and none of it has run.

| Word | Meaning |
| --- | --- |
| `check` | a pure function returning `boolean`, tried by a checker |
| `model module` | a stand-in for the outside world, used only by checks |
| `from start by step` | explore the states reachable from `start` |
| `running (a, b) in world` | run the tasks together in a model, then check where it ends up |
| `then tidy` | run `tidy` after those tasks have stopped |

### A state machine

An account holds some money and can be frozen. The whole machine is a starting state and a pure `step` function.

```typescript
state module vault exports { Account, Event, start, step };

type Money: Integer<0, 100>;   // only these 101 values exist

type Status = Open | Frozen;
type Account: { balance: Money, status: Status };
type Event = Deposit(Money) | Withdraw(Money) | Freeze | Unfreeze;

start: Account
start = { balance: 0, status: Open };

step: (Account, Event) => Account
step = (account, event) => match account.status {
  Open   then whenOpen(account, event)
  Frozen then whenFrozen(account, event)
};

whenOpen: (Account, Event) => Account
whenOpen = (account, event) => match event {
  Deposit(amount)  then deposit(account, amount)
  Withdraw(amount) then withdraw(account, amount)
  Freeze           then freeze(account)
  Unfreeze         then account
};

deposit: (Account, Money) => Account
deposit = (account, amount) => {
  if (amount > 100 - account.balance) { return account; }   // would not fit
  return { balance: account.balance + amount, status: account.status };
};

withdraw: (Account, Money) => Account
withdraw = (account, amount) => {
  if (amount > account.balance) { return account; }         // would overdraw
  return { balance: account.balance - amount, status: account.status };
};

freeze: (Account) => Account
freeze = (account) => {
  if (account.balance == 0) { return account; }             // nothing to protect
  return { balance: account.balance, status: Frozen };
};

whenFrozen: (Account, Event) => Account
whenFrozen = (account, event) => match event {
  Deposit(amount)  then account
  Withdraw(amount) then account
  Freeze           then account
  Unfreeze         then { balance: account.balance, status: Open }
};
```

“Never overdrawn” needs no test at all: `Money` has no negative values, so code that could produce one should not compile.

### Checking every input

The checks below are lines added to `module vault`. A `check` is a pure function returning `boolean`. The checker calls it with every value of its parameter types.

```typescript
check frozenBalanceStays: (Account, Event) => boolean
frozenBalanceStays = (before, event) => match before.status {
  Open   then true
  Frozen then step(before, event).balance == before.balance
};
```

There are 202 accounts and 204 events, so this is 41,208 cases. It passes, and it is a proof for this model, not a sample.

### Checking what can actually happen

Some things are only true of states the machine can reach. Naming a start and a step asks the checker to explore from there.

```typescript
check frozenHasMoney from start by step: (Account) => boolean
frozenHasMoney = (account) => match account.status {
  Open   then true
  Frozen then account.balance > 0
};
```

This passes over the 201 reachable states. Without `from start by step` it would fail on a frozen account with nothing in it, which is a value you can write but the machine never produces. On failure the checker would print the shortest list of events that leads there, as TLA+ does.

To support this the language needs:

- Bounded integers, with the compiler rejecting arithmetic that might leave the range.
- Parameter types that can be listed. `number`, `string` and unbounded lists cannot be.
- `check`, and a tool that runs it.

The two counts and both results come from a short simulation of this model, since there is no Trellis compiler.

### A model of the payment provider

A model is an ordinary handler that plays the part of the outside world. `Chance.either()` tells the checker to try both answers.

```typescript
model module shop exports { World, inShop, buy };

import { Order, Draft, Charging, Unsure, Paid, Cancelled } from state module order;
import { Store, Payments, Stop, Accepted, Refused, checkout } from shell module checkout;

effect Chance { query either: () => boolean; }

type Charges: Integer<0, 2>;
type World: { order: Order, charges: Charges };

check chargedCorrectly running (buy, buy) in inShop: (World) => boolean
chargedCorrectly = (end) => match end.order {
  Draft     then end.charges == 0
  Charging  then end.charges <= 1
  Unsure    then end.charges <= 1
  Paid      then end.charges == 1
  Cancelled then end.charges == 0
};

inShop: (() => void uses {Store, Payments}) => World uses Chance
inShop = (program) => {
  mutable order = Draft;
  mutable charges = 0;
  try {
    program();
    return { order: order, charges: charges };
  } handle {
    on Store.load do (id) => resume(order);
    on Store.save do (id, next) => { order = next; return resume(Answered(Ack)); };
    on Store.claim do (id) => {
      if (isDraft(order)) { order = Charging; return resume(Answered(true)); }
      return resume(Answered(false));
    };
    on Payments.charge do (id, amount) => {
      if (Chance.either()) { charges = oneMore(charges); return resume(Answered(Accepted)); }
      return resume(Answered(Refused));
    };
    on Payments.wasCharged do (id) => resume(charges > 0);
  }
};

buy: () => void uses {Store, Payments}
buy = () => {
  try {
    checkout(1, 10);
  } handle {
    on Stop.giveUp do (why) => {};
  }
};

isDraft: (Order) => boolean
isDraft = (order) => match order {
  Draft     then true
  Charging  then false
  Unsure    then false
  Paid      then false
  Cancelled then false
};

oneMore: (Charges) => Charges
oneMore = (n) => {
  if (n == 2) { return 2; }   // two is already wrong
  return n + 1;
};
```

### What the checker tries

The check runs two purchases at once and looks at the shop afterwards. You do not list the faults. The checker tries all of these:

- **Every order of calls.** Each call to the world is a point where the other task may run, because outside systems do not wait for you.
- **A crash.** The task stops just before or just after any call.
- **A lost reply.** A plain `mutation` answers `Unknown`, whether or not it happened.
- **Every answer.** Both sides of `Chance.either()`.

### Does every order settle?

Stop everything, run recovery once, then look.

```typescript
check everyOrderSettles running (buy, buy) then tidyUp in inShop: (World) => boolean
everyOrderSettles = (end) => settled(end);

settled: (World) => boolean
settled = (end) => match end.order {
  Draft     then end.charges == 0
  Charging  then false
  Unsure    then false
  Paid      then end.charges == 1
  Cancelled then end.charges == 0
};

// added to module shop, with: import { recover } from shell module checkout;
tidyUp: () => void uses {Store, Payments}
tidyUp = () => {
  try {
    recover(1);
  } handle {
    on Stop.giveUp do (why) => {};
  }
};
```

### Checking the web app

A model browser holds what the user last typed, what the server has saved and which requests are still waiting. At each step it types, presses save, or answers any one waiting request, which may fail or lose its reply.

```typescript
model module browser exports { World, rightResults, savedIsTrue };

import { State, Blank, Waiting, Shown, Broken, Request } from state module search;
import { BookId, Query } from pure module books;
import { Result, Ok } from pure module result;

type World: { app: State, typed: Result<Query>, server: List<BookId>, waiting: List<Request> };

// results on screen always match what was typed
rightResults: (World) => boolean
rightResults = (world) => match world.app.search {
  Shown(term, books) then world.typed == Ok(term)
  Blank               then true
  Waiting(term)      then true
  Broken(why)         then true
};

// anything shown as saved really is saved
savedIsTrue: (World) => boolean
savedIsTrue = (world) => all(world.app.saved, (id) => contains(world.server, id));

```

### Found so far

These come from short Python simulations of the same logic.

- **A double charge,** in a first checkout that had no `claim`.
- **Unsafe recovery,** when it runs beside a purchase. This happens with no faults at all.
- **An old reply,** shown in the web app under the wrong search.
- **A safety check is not enough.** An order can be stuck for good and still pass, so “something eventually happens” needs its own check.

## Memory

Memory is reference counted, and the compiler does the counting. It works out from your types what to copy and release, so you never write either. An editor or compiler flag can show where each one happens.

Lists and cases with fields are boxed. Numbers, booleans and cases without fields are not.

Knowing what it inserts, the compiler can also remove a copy and release that cancel out, and reuse memory that is about to be freed for the next value.

Five principles decide how this behaves:

1. **Every reference has one holder responsible for it:** a name, a field, or the statement computing it. An unnamed result, as in `sum(map(...))`, is released by its statement.
2. **A paused computation is a value you own.** Letting go of `resume` unwinds it and releases what it held, even if a handler stored it first.
3. **Memory management changes cost and timing, never results.**
4. **Everything inserted can be shown.**
5. **You write decisions, the compiler writes consequences.** When a file closes is a decision. Adding a holder is a consequence.

### Holding and releasing

A value is released after its last use. Passing it to a function only lends it. Storing something lent adds a holder, so the compiler inserts a copy of the reference:

```typescript
pure module sharing exports { main };

import { sum } from pure module standard/list;

main: () => number
main = () => {
  numbers = [2, 0];
  longer = addOne(numbers);
  return sum(longer) + sum(numbers);   // 3 + 2 = 5
};

addOne: (List<number>) => List<number>
addOne = (list) => [1, ...list];   // list is only lent, so it is left as it was
```

### Outside resources

Memory needs nothing from you. A file or socket does, because closing it matters. A type for one says what happens on release with `onRelease`, and `using` holds a value to the end of its block, so you know when that is.

```typescript
shell module sockets exports { Socket, Network };

type Socket = Socket(number)
  onRelease = (socket) => match socket {
    Socket(id) then Network.close(id)
  };

effect Network { mutation close: (number) => void; }
```

How the effects of `onRelease` show up in `uses` is not designed yet.

### Still open

- The principles have not been tested for holes against real programs.
- Releasing a very deep structure recurses deeply.
- Arenas and pools might need a way to replace the built-in counting. That waits until something needs it.

### Shared mutable cells

A `mutable` is local to one function. Mutable cells that can be shared and passed around are different: they change what a program means, so they are a visible effect, much like [Koka’s](https://koka-lang.github.io/koka/doc/book.html) `st<h>`. The `h` stops a cell escaping the handler that owns it.

```typescript
shell module heap exports { Heap };

// declaration only: the handler is not designed yet
effect Heap<h> {
  mutation reference<T>: (T) => Reference<h, T>;
  query read<T>:        (Reference<h, T>) => T;
  mutation write<T>:    (Reference<h, T>, T) => void;
}
```

## Native code

A module vouches for native code by putting `trusted` in front of its role. In a trusted module, a function that does not list a native effect in its `uses` calls the native code, and one that does list it leaves that to its caller, which is how a test stands in. The compiler builds this for [functions written in C](guide/native.md), and not yet `native/memory`.

```typescript
trusted shell module native/memory exports { Raw };

// implemented in C or LLVM, so there are no bodies
external effect Raw {
  mutation allocate<T>: (T) => Pointer<T>;
  query read<T>:        (Pointer<T>) => T;
  mutation write<T>:    (Pointer<T>, T) => void;
  mutation free<T>:     (Pointer<T>) => void;
}
```

Native functionality enters the language as an `external` effect, and only `trusted` code may hide it. Module `native/memory` shown here is the first example.

1. **All native calls go through an `external` effect,** so they show up in `uses` like any other effect.
2. **Only `trusted` code may hide that effect.** It is the author’s promise that the wrapper is safe, and searching for `trusted` finds every such promise.
3. **`Pointer` never reaches ordinary code.** A `trusted` module wraps it in a type of its own.
4. **Native operations are `query`, `mutation` or `final`, never `pause`,** because C code cannot hand back a resumable continuation.

Tests can handle `Raw` with a fake heap that reports leaks and double frees. The weak point is that the compiler cannot check a `trusted` promise, and a wrong one breaks every guarantee above it.

## Building a web app

The web app worked example has the decisions and the server calls. This page adds what it takes to run it in a browser. It is a proposal, and none of it has run.

### The pieces

| Piece | Role | Who writes it |
| --- | --- | --- |
| `search`, `books` | decide what happens | you, in the worked example |
| `page` | turns a state into a page | you |
| `html` | the page as plain data | a library, once |
| `browser` | what JavaScript provides | the runtime |
| `main` | connects them | you |

### The page is data

`view` returns a description of the page, with the events already attached. It has no effects, so a test can call it and look at the result.

```typescript
pure module html exports { Html, Text, Column, TextBox, Button };

type Html<E> = Text(string) | Column(List<Html<E>>) | TextBox((string) => E) | Button(string, E);
```

```typescript
state module page exports { view };

import { State, Search, Blank, Waiting, Shown, Broken, Event, PressedSave, typedEvent } from state module search;
import { Book } from pure module books;
import { Html, Text, Column, TextBox, Button } from pure module standard/html;
import { map } from pure module standard/list;

view: (State) => Html<Event>
view = (state) => Column([TextBox(typedEvent), results(state.search)]);

results: (Search) => Html<Event>
results = (search) => match search {
  Blank              then Column([])
  Waiting(term)      then Text("searching")
  Shown(term, books) then Column(map(books, row))
  Broken(why)        then Text(why)
};

row: (Book) => Html<Event>
row = (book) => Button(book.title, PressedSave(book.id));
```

### Bindings

What JavaScript provides is declared as `external` effects, with no bodies.

```typescript
shell module browser exports { App, Browser, Fetch };

import { Html } from pure module standard/html;
import { Result } from pure module result;

type App<S, E, R, F>: {
  start: S,
  update: (S, E) => { state: S, requests: List<R> },
  view: (S) => Html<E>,
  perform: (R) => E uses F
};

// draw, wait for a click or a reply, update, start the requests, repeat
external effect Browser {
  mutation run<S, E, R, F>: (App<S, E, R, F>) => void uses F;
}

external effect Fetch {
  query get: (string) => Result<string>;
  mutation post: (string, string) => Reply<Result<string>>;
}
```

The loop is part of the runtime because it has to wait for several things at once, which Trellis cannot yet express.

Nothing checks the kind of an external operation. Declare as a `query` something that changes data, and the compiler will believe you. These lines deserve the same care as `trusted` code.

### The entry point

`main` is the only module that knows about URLs. It answers `Api` with `Fetch`.

```typescript
shell module main exports { main };

import { BookId, Query } from pure module books;
import { start, update } from state module search;
import { view } from state module page;
import { Api, perform } from shell module web;
import { Browser, Fetch } from shell module standard/browser;
import { Result, Ok, Err } from pure module result;

main: () => void uses {Browser, Fetch}
main = () => {
  try {
    Browser.run({ start: start, update: update, view: view, perform: perform });
  } handle {
    on Api.find do (term) => resume(Fetch.get(searchUrl(term)));
    on Api.add do (id) => resume(added(id, Fetch.post("/list", asJson(id))));
  }
};

added: (BookId, Reply<Result<string>>) => Reply<Result<BookId>>
added = (id, reply) => match reply {
  Answered(result) then Answered(accepted(id, result))
  Unknown          then Unknown
};

accepted: (BookId, Result<string>) => Result<BookId>
accepted = (id, result) => match result {
  Ok(body) then Ok(id)
  Err(why) then Err(why)
};

// bodies left out: string operations are not designed yet
searchUrl: (Query) => string
asJson: (BookId) => string
```

### Testing

- `update` and `view` are pure, so they can be tested with plain values.
- A model handler for `Api` stands in for the server, without touching `Fetch`.
- Only `main` and the runtime need a real browser.

### Compiling

The quickest route is to emit JavaScript first, using `async` for operations that answer later. That gets a real app running and lets the language be judged before the low-level work.

With LLVM the target is WebAssembly, with JavaScript glue because WebAssembly cannot touch the page itself. Waiting on `fetch` can use [JSPI](https://web-platform-dx.github.io/web-features-explorer/features/wasm-jspi), which all major browsers support in their recent versions.

### Not designed yet

- How an `external` operation says it `uses` the effects of a function it is given.
- More than these four kinds of page element, and styling.
- Cancelling a request whose answer no longer matters.
- Addresses and navigation within the app.
- The server side.

## Quick reference

| Construct | Form | Notes |
| --- | --- | --- |
| Module | `pure module geometry exports { Shape, area };` | one per file; lists everything it offers, including union cases |
| Module roles | `pure module`, `state module`, `shell module` | says what a module may hold and import |
| Effect | `effect Log { mutation log: (string) => void; }` | each operation is `query`, `mutation`, `pause` or `final` |
| Import | `import { Shape, area } from pure module geometry;` | every name used is listed, including union cases |
| Signature | `sum: (List<number>) => number` | on the line above the definition |
| Binding | `x = 1;` | cannot be assigned again |
| Mutable binding | `mutable x = 1; x = 2;` | assigned only by the declaring function |
| Scoped binding | `using file = ...;` | held to the end of the block |
| Function | `double = (n) => n * 2;` | always an arrow function; a last parameter \`...x\` takes any number |
| Block body | `(n) => { return n; }` | `return` is required in a block |
| Type line | `double: (number) => number` | required on top-level functions |
| Effects on a type | `(number) => number uses {Log, Fail}` | no `uses` means pure |
| Generics | `apply<A, B, E>: (A => B uses E, A) => B uses E` | `E` stands for a set of effects |
| Record | `{ count: 1, value: v }` | read a field with `box.count` |
| Union type | `type Tree<T> = Leaf \| Branch(Tree<T>, T, Tree<T>);` | each case is a constructor; type Name: shape names an existing shape |
| List | `[1, 2, 3]`, `[x, ...list]` | read with `list[0]` |
| Pipe | `x \|> f(y)` | means `f(x, y)`; `x \|> f` means `f(x)` |
| Match | `match list { [] then 0 [h, ...t] then h }` | one arm per line; must cover every case |
| Condition | `if (c) { ... } else { ... }` |  |
| Effect handling | `try { ... } handle { on Effect.op do (x) => resume(v) }` | one block can cover several effects |
| Comment | `// text` | to the end of the line |

| Operators | Works on |
| --- | --- |
| `+` `-` `*` `/` | `number`, `integer`; `+` also joins strings |
| `%` | `integer` |
| `==` `!=` | `number`, `integer`, `boolean`, `string`, and unions whose cases carry no values |
| `<` `<=` `>` `>=` | `number` |
| `&&` `\|\|` `!` | `boolean` |

| Type | Values | Boxed |
| --- | --- | --- |
| `number` | 64-bit floating point | no |
| `boolean` | `true`, `false` | no |
| `string` | text in double quotes, or a template in backticks | not decided |
| `void` | the result of an operation that returns nothing | no |
| `never` | no values; the result of a `final` operation | no |
| record | named fields | yes |
| union | one of several constructors | constructors with arguments |
| `List<T>` | values in order, side by side in memory | yes |
| function | `(A) => B uses E` | closures: not decided |
| `Pointer<T>` | a raw address, in trusted code only | it is the box |
| `Reference<h, T>` | a mutable cell owned by heap `h` | yes |

The list functions are in `standard/list`.

| List operation | Gives |
| --- | --- |
| `list[index]`, `length`, `set` | read, count, replace |
| `map`, `filter`, `fold`, `sum` | transform and combine |
| `contains`, `all` | ask a question |

**Keywords:** `module` `exports` `import` `from` `type` `trusted` `external` `effect` `query` `mutation` `pause` `final` `uses` `once` `try` `handle` `resume` `using` `mutable` `on` `do` `if` `else` `match` `then` `return` `true` `false` `where` `is`, `pure` `state` `shell` before `module`, and `spawn` before a name

**Built-in types:** `number`, `boolean`, `string`, `void`, `never`, `List<T>`, `integer`, `Map<K, V>`, `Option<T>`, `Pointer<T>`, `Reference<h, T>`, `Integer<a, b>`, `Reply<T>`, `Ack`, `Decoded<T>`

**Built-in cases, never imported:** `true`, `false`, `Some`, `None`, `Answered`, `Unknown`, `Ack`, `Valid`, `Invalid`

**List operations:** `[...]`, `list[index]`, `length`, `set`, `map`, `filter`, `fold`, `sum`, `contains`, `all`

**Hooks:** `onRelease`

**Native operations (`native/memory`):** `allocate`, `read`, `write`, `free`

**Heap operations (`heap`):** `reference`, `read`, `write`

There is no standard library and no built-in input or output.

## Compiling to LLVM

The key pieces can all be lowered to LLVM, and small hand-written tests support the plan.

- **Effects:** each handler is passed down as a hidden argument holding its code and environment ([evidence passing](https://www.microsoft.com/en-us/research/?p=769738)). A clause that ends by calling `resume` is then just an indirect call, which LLVM can often inline.
- **Other clauses,** such as those for `pause`: each such handler runs its body on a separate small stack, and `perform` switches stacks. This follows [Lexa](https://cs.uwaterloo.ca/~yizhou/papers/lexa-oopsla2024.pdf), and needs a little assembly per CPU architecture.
- **Why not LLVM coroutines:** every function between the handler and the `perform` would have to become a coroutine. LLVM also [does not guarantee their compatibility](https://llvm.org/docs/Coroutines.html) across releases.
- **Memory:** reference counting inserted by the compiler, with reuse of freed memory, as in [Perceus](https://www.microsoft.com/en-us/research/?p=751681). Immutable strict data rarely forms cycles, but mutable cells can, and the first version would leak those.

| Tested mechanism | Time per operation |
| --- | --- |
| `fun`ction operation, handler known and inlined | 0.6 ns |
| tail-resuming operation, indirect call through evidence | 1.2 ns |
| LLVM coroutine resume and suspend (one frame only) | 2.4 ns |
| Stack switch to the handler and back | 5 ns |

These are microbenchmarks with LLVM 18.1.3 on a 2.6 GHz Intel Xeon, including a few instructions of loop work. The current release is [LLVM 23.1](https://releases.llvm.org/23.1.0/docs/ReleaseNotes.html), which I did not test.

The tests also turned up two traps:

- A stack switch that ends in `ret` took 20 ns, four times longer than one ending in an indirect jump.
- The faster switch was built with control-flow protection off. Hardware shadow stacks would need handling.

## Build order and open choices

The aim is a Trellis compiler written in Trellis. A throwaway Python compiler gets it started, and both emit LLVM IR for `clang`.

The first compiler covers a subset: no `pause`, no work after `resume`, no memory release, and none of `where`, `decode`, `Reply` or role checks.

| Step | Build | Done when |
| --- | --- | --- |
| 0 | A grammar for the subset | the examples parse |
| 1 | Test programs with expected output and expected errors | every feature has one |
| 2 | Python: parsing and modules | the tests parse |
| 3 | Python: types, effects, exhaustiveness | bad programs are rejected |
| 4 | A small C runtime, and IR for the core language | tests without effects pass |
| 5 | `final`, tail-resuming clauses and `external` effects | all tests pass |
| 6 | The compiler again, in Trellis | it passes all tests |
| 7 | It compiles itself, twice | both outputs are identical |
| 8 | Delete the Python | a clean checkout builds with `clang` |
| 9 | Add the rest, in Trellis | each with tests first |

### Not yet designed

- How closures and strings are allocated and released.
- How the effects of `onRelease` show up in `uses`.
- The handler for `Heap`, and how `h` stops cells escaping.
- Timers and channels. Geometry, set aside for now.
- How releasing a very deep structure avoids deep recursion.
- Whether a named shape can refer to itself.
- Renaming imports.
- Literal patterns.
- Input and output beyond files, arguments and printing.
- Requiring that a type parameter supports an operation, such as comparison.
- Lending a once value, so a function such as filter can look at it and keep it.
- Bounded integers, check declarations and the tool that runs them.
- From the trial: running tasks side by side in a check, and checks that something eventually happens.

### Filled in for this draft, not yet discussed

- An out-of-range list index stops the program.
- `return` inside a `match` arm returns from the function.
- `{` after `=>` opens a block, unless `name:` or `...` follows.
- Modules cannot import each other.
- No loops.
- The operator list.
- The `never` type.
- One `handle` block covering several effects on one `try`.
- The list operations.
- How `match` arms are laid out, and constructors arriving with an imported type.
- Arguments are evaluated from left to right.
- Calling `resume` continues with the same handler still in place.

The choice that would most change the design is still how often a continuation can be resumed. The proposal is at most once. Allowing more would enable backtracking, but needs stack copying and complicates memory management.
