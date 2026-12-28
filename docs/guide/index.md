# What Trellis is for

More and more code is written by LLMs. They produce it very quickly and often get it wrong: a case is missed, something is changed that should not have been, a failure is never handled. Trellis is designed so that the easiest program to write is a correct one, a pit of success. Types spell out every possible case, and a function's type lists every side effect it can cause. The compiler checks that all of them are dealt with.

It also keeps deciding apart from doing. Pure code works out answers from what it is given. State code says which states a program can be in and how it moves between them. Neither can touch the outside world, so both can be tested exhaustively, and a thin shell does the rest.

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

## 3. Effects {#effects}
A side effect is anything a function does besides returning a value. Trellis puts every one in the function's type, lets the caller decide how it is carried out, and says what that code may do with it. [Effects](effects.html)

### In the type {#effects-in-types}
Each effect is listed after `uses`, and every caller has to list it too, so none can be added without it showing. Only `trusted` modules may [call C](native.html) without listing it.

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

### Handlers {#effect-handlers}
An effect declares operations without saying what they do. The nearest `try` that handles the effect decides, and it must cover every operation. `resume` returns a value to where the operation was called. A test can handle an effect with its own answers, and so produce any failure it needs.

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

### Kinds {#kinds-of-effect}
Each operation is one of four kinds, which says what the code handling it may do.

| Kind | Meaning | `resume` |
| --- | --- | --- |
| `query` | Read something | Call or keep |
| `mutation` | Change something | Call or keep |
| `pause` | Let others run first | Call, keep or drop |
| `final` | Stop here | None |

Dividing by zero stops a program. Here it is a `final` operation instead, so it is in the type and a caller has to handle it.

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

## 4. Module roles {#module-roles}
A program is split into modules, and the first line of each gives it a role. The role limits what the module can do, so you know that before reading any further.

| Role | What goes in it | Can import |
| --- | --- | --- |
| `shell` | Printing, files, the network, the screen | Any module |
| `state` | A program's states and the steps between them | `state` and `pure` |
| `pure` | Types and functions | `pure` |

Only a `shell` module can export an effect. A `state` or `pure` module can use one only if it handles it itself, or was given it by the caller. [Modules](modules.html)

<figure class="drawing" data-drawing="modules"></figure>

<!-- note: «import Process» A pure module reaching for a shell one. -->

```typescript
pure module main exports main;

import Process from shell module standard/system;   // error: a pure module cannot import standard/system, a shell module

main: () => void
main = () => {};
```

## 5. Tasks {#tasks}
`spawn` runs a call on another core and `await` collects the result. A task’s effects are performed where it is awaited, so their order does not depend on timing. Values never change, so tasks cannot interfere through shared data, and `parallelMap` shares a whole list out among the cores. [Tasks](concurrency.html)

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

## 6. Mutability and ownership {#ownership}
Values never change: changing a list or a record makes a new one. `mutable` lets a name be given a new value, and only the function that declares it can do that. The compiler counts references and frees memory, so no code does. [Basics](basics.html#values-and-names)

<!-- note: «demo()» demo is pure, although it assigns a name. -->

```typescript
shell module main exports main;

import Process from shell module standard/system;
import demo from pure module shelf;

main: () => void uses Process
main = () => Process.print(demo() + "\n");
```

<!-- note: «mutable count» This name can be assigned again. -->
<!-- note: «() => count» A function takes a copy of the value as it is here. -->
<!-- note: «added(few)» Passing a list only lends it, so few is unchanged. -->

```typescript
pure module shelf exports demo;

import length, sum from pure module standard/list;
import toString from pure module standard/number;

demo: () => string
demo = () => {
  mutable count = 2;
  before = () => count;
  count = count + 1;

  few = [2, 3];
  more = added(few);
  return `${before()} then ${count}, ${length(few)} then ${length(more)}`;
};

added: (List<integer>) => List<integer>
added = (list) => [1, ...list];
```

```text
2 then 3, 2 then 3
```

### Used once
Some values can be used only once. `resume` is one, because running the rest of a function twice would repeat its effects. A value that holds one, such as a list of paused tasks, is also used once. [Running once](effects.html#running-once)

<!-- note: «resume(2)» A second use of the same resume. -->

```typescript
shell module main exports main;

import toString from pure module standard/number;

effect Ask { query ask: () => integer; }

main: () => void
main = () => {
  try {
    toString(Ask.ask());
  } handle {
    on Ask.ask do () => {
      resume(1);
      resume(2);   // error: resume is already used
    };
  }
};
```

## 7. A worked example {#a-worked-example}
{: .wide}
Book a flight, a hotel and a car, or none of them. Make a desk full and book: the list shows each state the trip went through.

- `main` (shell) turns what each desk says into an event.
- `booking` (shell) has the `Desk` effect and a task for each part, and stops at a part that is sold out.
- `trip` (state) lists every state there is and what each event does to it.
- `screen` (state) draws them. A new state does not compile until it is drawn.
- `parts` (pure) has the names and prices, bounded so the total fits.

<div class="demo" data-app="booking" data-files="main.trl booking.trl trip.trl screen.trl parts.trl"></div>

<p class="actions"><a class="primary" href="playground.html">Try it in the playground</a></p>
