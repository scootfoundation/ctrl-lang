# What Trellis is for

Trellis is a language for code written by LLMs. They write a lot of code quickly and often get it wrong, so the language is designed to make the correct program the easiest one to write: a pit of success.

- A function's type lists every side effect it can cause.
- Each module declares whether it may affect anything outside itself.
- Forgotten cases, out-of-range numbers and unlisted effects do not compile.
- Decisions can live in pure code, where they are easy to test thoroughly.

The cost is more verbose code, which matters less when an LLM writes it.

You can run and edit the examples. The first run downloads the compiler, about 25 MB. Outlined code has a note: point at it or tap it. Click a file name to open or close it. In the drawings, the trellis is the source code and the plant is that code running.

## 1. Pure functions {#pure-functions}
A function with no `uses` in its type has no side effects: the same arguments give the same result. It can be tested by calling it, with nothing to set up. [Basics](basics.html)

<figure class="drawing" data-drawing="flow"></figure>

```typescript
shell module main exports main;

import Process from shell module standard/system;
import summary from pure module orders;

main: () => void uses Process
main = () => Process.print(summary([3, 12, 7, 20]) + "\n");
```

<!-- note: «summary: (List<integer>) => string» No uses clause, so this function is pure. -->
<!-- note: «large = » A name is assigned once, unless it is marked mutable. -->
<!-- note: «orders |> filter» x |> f(y) means f(x, y). -->
<!-- note: «map(double)» Functions are values and can be passed around. -->
<!-- note: «`${plural» Backticks make a template. -->
<!-- note: «if (count == 1)» if has a value, so it can be the whole body. -->

```typescript
pure module orders exports summary;

import sum, map, filter, length from pure module standard/list;
import toString from pure module standard/number;

summary: (List<integer>) => string
summary = (orders) => {
  large = orders |> filter((n) => n > 5);
  total = sum(large |> map(double));
  return `${plural(length(large), "order")} worth ${toString(total)}`;
};

plural: (integer, string) => string
plural = (count, word) => if (count == 1) then "1 " + word else toString(count) + " " + word + "s";

double: (integer) => integer
double = (n) => n * 2;
```

```text
3 orders worth 78
```

## 2. Types that cover every case {#types}
A type can list exactly the values that are possible: which cases there are, and how large a number can be. The compiler rejects code that misses a case or could leave the range.

### Unions and exhaustive matching {#unions-and-exhaustive-matching}
A union is one of several cases. `match` has to handle all of them, so adding a case makes the compiler point at every place that needs updating. Records hold named fields. [Records and unions](basics.html#records-and-unions)

<figure class="drawing" data-drawing="match"></figure>


```typescript
shell module main exports main;

import Process from shell module standard/system;
import Fruit, Apple, Pear, Quince, use from pure module fruit;

main: () => void uses Process
main = () => {
  Process.print(use(Pear(4)) + "\n");
  Process.print(use(Quince) + "\n");
};
```

<!-- note: «type Fruit» A union of three cases. Two carry a value. -->
<!-- note: «match fruit» Leaving a case out is a compile error. -->

```typescript
pure module fruit exports Fruit, Apple, Pear, Quince, use;

import toString from pure module standard/number;

type Fruit = Apple(integer) | Pear(integer) | Quince;

use: (Fruit) => string
use = (fruit) => match fruit {
  Apple(count) then toString(count) + " apples for pressing"
  Pear(count) then toString(count) + " pears for the table"
  Quince then "quince for jam"
};
```


```text
4 pears for the table
quince for jam
```

### Bounded integers {#bounded-integers}
A number often has a valid range. Putting the range in the type means a value that could fall outside it is rejected when compiling. [Checked types](basics.html#checked-types)

<figure class="drawing" data-drawing="checked"></figure>


```typescript
shell module main exports main;

import Process from shell module standard/system;
import total from pure module pricing;
import toString from pure module standard/number;

main: () => void uses Process
main = () => Process.print(toString(total(9, 3)) + "\n");
```

<!-- note: «type Price» A whole number from 0 to 20. -->
<!-- note: «price * quantity» At most 20 × 5 = 100, so this fits Money. Widen a bound and it does not compile. -->

```typescript
pure module pricing exports Price, Quantity, Money, total;

type Price: Integer<0, 20>;
type Quantity: Integer<0, 5>;
type Money: Integer<0, 100>;

total: (Price, Quantity) => Money
total = (price, quantity) => price * quantity;
```


```text
27
```

## 3. Effects in types {#effects-in-types}
A side effect is anything a function does besides returning a value. Each one is listed after `uses`, and every caller has to list it too, so none can be added without it showing. Only `trusted` modules may [call C](native.html) without listing it.

<!-- note: «uses Process» main calls report, so it lists Process as well. -->

```typescript
shell module main exports main;

import Process from shell module standard/system;
import report from shell module report;

main: () => void uses Process
main = () => report(21);
```

<!-- note: «uses Process» report prints, and its type says so. -->

```typescript
shell module report exports report;

import Process from shell module standard/system;
import toString from pure module standard/number;

report: (integer) => void uses Process
report = (n) => Process.print(toString(n * 2) + "\n");
```


```text
42
```

Printing from a function that does not list it is a compile error:

```typescript
shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;

main: () => void uses Process
main = () => Process.print(toString(double(21)) + "\n");

double: (integer) => integer
double = (n) => {
  Process.print("doubling\n");   // error: double does not say it uses Process
  return n * 2;
};
```

## 4. Effect handlers {#effect-handlers}
An effect declares operations without saying what they do. The nearest `try` that handles the effect decides, and it must cover every operation. `resume` returns a value to where the operation was called. It can only be called once. A test can handle an effect with its own answers, and so produce any failure it needs. [Effects](effects.html)

<figure class="drawing" data-drawing="run"></figure>

<!-- note: «uses Fail» Counter is handled here, so only Fail is left. -->
<!-- note: «resume(count)» Answers Counter.current and carries on. -->

```typescript
shell module main exports main;

import Process from shell module standard/system;
import Counter, Fail, work from shell module counter;

main: () => void uses Process
main = () => {
  try {
    Process.print(counted() + "\n");
  } handle {
    on Fail.fail do (reason) => {
      Process.print(reason + "\n");
    };
  }
};

counted: () => string uses Fail
counted = () => {
  mutable count = 0;
  try {
    return work();
  } handle {
    on Counter.current do () => resume(count);
    on Counter.add do (n) => {
      count = count + n;
      return resume();
    };
  }
};
```

<!-- note: «effect Counter» Operations only: there is no implementation here. -->
<!-- note: «final fail» A final operation never returns to its caller. -->
<!-- note: «uses {Counter, Fail}» work asks for both effects. -->

```typescript
shell module counter exports Counter, Fail, work;

effect Counter {
  query current: () => integer;
  mutation add: (integer) => void;
}

effect Fail { final fail: (string) => never; }

work: () => string uses {Counter, Fail}
work = () => {
  Counter.add(3);
  Counter.add(4);
  if (Counter.current() > 5) { Fail.fail("too big"); }
  return "ok";
};
```


```text
too big
```

## 5. Kinds of effect {#kinds-of-effect}
Each operation is one of four kinds, which says what the code handling it may do.

| Kind | Meaning | `resume` |
| --- | --- | --- |
| `query` | Read something | Call or keep |
| `mutation` | Change something | Call or keep |
| `pause` | Let others run first | Call, keep or drop |
| `final` | Stop here | None |

Dividing by zero stops a program. Here it is a `final` operation instead, so it is in the type and a caller has to handle it. [Effects](effects.html)

<!-- note: «split(0)» Nobody to split between. -->
<!-- note: «resume(people)» Answers the query. -->
<!-- note: «on Division.byZero» Final: there is no resume, and share does not carry on. -->

```typescript
shell module main exports main;

import Process from shell module standard/system;
import Ledger, Division, share from shell module bill;
import toString from pure module standard/number;

main: () => void uses Process
main = () => {
  split(3);
  split(0);
};

split: (integer) => void uses Process
split = (people) => {
  try {
    share(90);
  } handle {
    on Ledger.people do () => resume(people);
    on Ledger.record do (each) => {
      Process.print(toString(each) + " each\n");
      return resume();
    };
    on Division.byZero do () => { Process.print("nobody to pay\n"); };
  }
};
```

<!-- note: «query people» Asks, and changes nothing. -->
<!-- note: «mutation record» Changes something. -->
<!-- note: «final byZero» Never returns. -->
<!-- note: «uses {Ledger, Division}» Everything share can do. -->

```typescript
shell module bill exports Ledger, Division, share;

effect Ledger {
  query people: () => integer;
  mutation record: (integer) => void;
}

effect Division { final byZero: () => never; }

share: (integer) => void uses {Ledger, Division}
share = (total) => Ledger.record(divide(total, Ledger.people()));

divide: (integer, integer) => integer uses Division
divide = (total, people) => {
  if (people == 0) { Division.byZero(); }
  return total / people;
};
```

```text
30 each
nobody to pay
```

## 6. Module roles {#module-roles}
The first line of a module gives its role. A `shell` module can import anything, a `state` module only `state` and `pure` ones, and a `pure` module only `pure` ones. [Modules](modules.html)

<figure class="drawing" data-drawing="modules"></figure>

<!-- note: «import Process» A pure module reaching for a shell one. -->

```typescript
pure module main exports main;

import Process from shell module standard/system;   // error: a pure module cannot import standard/system, a shell module

main: () => void
main = () => {};
```

## 7. Tasks {#tasks}
`spawn` runs a call on another core and `await` collects the result. A task’s effects are performed where it is awaited, so their order does not depend on timing. [Tasks](concurrency.html)

<figure class="drawing" data-drawing="tasks"></figure>

<!-- note: «spawn work("a")» Starts a task. -->
<!-- note: «await(b)» b is awaited first, so its line is logged first. -->

```typescript
shell module main exports main;

import Process from shell module standard/system;
import Log, work from shell module jobs;
import toString from pure module standard/number;
import await from pure module standard/task;

main: () => void uses Process
main = () => {
  mutable count = 0;
  try {
    Process.print(toString(both()) + "\n");
    Process.print(toString(count) + " lines\n");
  } handle {
    on Log.log do (text) => {
      count = count + 1;
      Process.print(text + "\n");
      return resume();
    };
  }
};

both: () => integer uses Log
both = () => {
  a = spawn work("a");
  b = spawn work("b");
  return await(b) + await(a);
};
```


<!-- note: «uses Log» Logging is an effect, inside a task too. -->

```typescript
shell module jobs exports Log, work;

effect Log { mutation log: (string) => void; }

work: (string) => integer uses Log
work = (name) => {
  Log.log(name + " done");
  return 1;
};
```


```text
b done
a done
2
2 lines
```

## 8. Sharing out a list {#sharing-out-a-list}
`parallelMap` applies a function to each item of a list using every core, and keeps the order. `race` returns whichever task finishes first. That depends on timing, so it is an effect.

<!-- note: «parallelMap([» Like map, spread across cores. -->

```typescript
shell module main exports main;

import Process from shell module standard/system;
import steps from pure module collatz;
import parallelMap from pure module standard/task;
import sum from pure module standard/list;
import toString from pure module standard/number;

main: () => void uses Process
main = () => Process.print(toString(sum(parallelMap([6, 7, 27, 97], steps))) + "\n");
```


```typescript
pure module collatz exports steps;

steps: (integer) => integer
steps = (n) => count(n, 0);

count: (integer, integer) => integer
count = (n, taken) => {
  if (n == 1) { return taken; }
  if (n % 2 == 0) { return count(n / 2, taken + 1); }
  return count(3 * n + 1, taken + 1);
};
```


```text
253
```

## 9. A worked example {#a-worked-example}
{: .wide}
Book a flight, a hotel and a car, or none of them. `main` is the only `shell` module: it starts the page with the [web UI library](ui.html). `screen` is `pure` and holds the page's state and drawing. `booking` is `pure`: it asks for what it needs through the `Desk` effect, spawns a task for each part, and handles the effect two ways, one that books and one that only plans.

<div class="demo" data-app="booking" data-files="main.trl screen.trl booking.trl"></div>

## Try it

You need clang. It has only been tried on x86-64 Linux.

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

Build and run:

```
./trellis hello hello-program
./hello-program
```

The [reference pages](basics.html) cover what works today. The [language reference](https://github.com/scootfoundation/trellis-lang/blob/main/docs/reference.md) is the full design, [much of it unbuilt](limits.html). You can also write Trellis in the [playground](playground.html), with nothing to install. Also: [book search](books/), an app written in Trellis.
