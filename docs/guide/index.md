# What Trellis is for

Trellis is a language for code written by LLMs. They write a lot of code quickly and often get it wrong, so the language is designed to make the correct program the easiest one to write: a pit of success.

- A function's type lists every side effect it can cause.
- Each module declares whether it may affect anything outside itself.
- Forgotten cases, out-of-range numbers and unlisted effects do not compile.
- Decisions can live in pure code, where they are easy to test thoroughly.

The cost is more verbose code, which matters less when an LLM writes it.

<p class="actions"><a class="primary" href="#modules-and-functions">Start the tour</a> <a href="playground.html">Playground</a></p>

You can run and edit the examples. The first run downloads the compiler, about 25 MB. Outlined code has a note: point at it or tap it. In the drawings, the trellis is the source code and the plant is that code running.

## 1. Modules and functions {#modules-and-functions}
A program is a folder of modules, one per file, and it starts at `main` in the `main` module. The first line of a module says what it may do and what it exports, so a reader knows both before reading further.

<!-- note: «pure module greeting» This module cannot affect anything outside itself. -->
<!-- note: «greet: (string» The type goes on its own line, above the definition. -->
<!-- note: «`Hello» Backticks make a template. -->

```typescript
pure module greeting exports greet;

greet: (string, integer) => string
greet = (name, count) => `Hello ${name}, you have ${count} new ${plural(count)}.`;

plural: (integer) => string
plural = (count) => if (count == 1) then "message" else "messages";
```

<!-- note: «import greet» An import names the module’s role too. -->
<!-- note: «mutable count» Names are fixed unless marked mutable. -->

```typescript
shell module main exports main;

import Process from shell module standard/system;
import greet from pure module greeting;

main: () => void uses Process
main = () => {
  mutable count = 2;
  count = count + 1;
  Process.print(greet("Ada", count) + "\n");
};
```

```text
Hello Ada, you have 3 new messages.
```

## 2. Pure functions {#pure-functions}
A function with no `uses` in its type has no side effects: the same arguments give the same result. It can be tested by calling it, with nothing to set up. [Basics](basics.html)

<figure class="drawing" data-drawing="flow"></figure>

<!-- note: «total: (List» No uses clause, so this function is pure. -->
<!-- note: «|> filter» x |> f(y) means f(x, y). -->

```typescript
pure module orders exports total;

import sum, map, filter from pure module standard/list;

total: (List<integer>) => integer
total = (orders) => sum(orders |> filter((n) => n > 5) |> map(double));

double: (integer) => integer
double = (n) => n * 2;
```

```typescript
shell module main exports main;

import Process from shell module standard/system;
import total from pure module orders;
import toString from pure module standard/number;

main: () => void uses Process
main = () => Process.print(toString(total([3, 12, 7, 20])) + "\n");
```

```text
78
```

## 3. Unions and exhaustive matching {#unions-and-exhaustive-matching}
A union is one of several cases. `match` has to handle all of them, so adding a case makes the compiler point at every place that needs updating. Records hold named fields. [Records and unions](basics.html#records-and-unions)

<figure class="drawing" data-drawing="match"></figure>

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

```text
4 pears for the table
quince for jam
```

## 4. Bounded integers {#bounded-integers}
A number often has a valid range. Putting the range in the type means a value that could fall outside it is rejected when compiling. [Checked types](basics.html#checked-types)

<figure class="drawing" data-drawing="checked"></figure>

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

```typescript
shell module main exports main;

import Process from shell module standard/system;
import total from pure module pricing;
import toString from pure module standard/number;

main: () => void uses Process
main = () => Process.print(toString(total(9, 3)) + "\n");
```

```text
27
```

## 5. Effects in types {#effects-in-types}
A side effect is anything a function does besides returning a value. Each one is listed after `uses`, and every caller has to list it too, so none can be added without it showing. Only `trusted` modules may [call C](native.html) without listing it.

<!-- note: «uses Process» report prints, and its type says so. -->

```typescript
shell module report exports report;

import Process from shell module standard/system;
import toString from pure module standard/number;

report: (integer) => void uses Process
report = (n) => Process.print(toString(n * 2) + "\n");
```

<!-- note: «uses Process» main calls report, so it lists Process as well. -->

```typescript
shell module main exports main;

import Process from shell module standard/system;
import report from shell module report;

main: () => void uses Process
main = () => report(21);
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

## 6. Effect handlers {#effect-handlers}
An effect declares operations without saying what they do. The nearest `try` that handles the effect decides, and it must cover every operation. `resume` returns a value to where the operation was called. [Effects](effects.html)

<figure class="drawing" data-drawing="run"></figure>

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

```text
too big
```

## 7. Swapping handlers {#swapping-handlers}
The caller chooses the handler, so a test can supply its own answers to code that would otherwise read the outside world. The code under test is unchanged.

<figure class="drawing" data-drawing="gardeners"></figure>

<!-- note: «Weather.rain()» plan cannot tell who answers. -->

```typescript
shell module weather exports Weather, plan;

effect Weather { query rain: () => integer; }

plan: () => string uses Weather
plan = () => if (Weather.rain() > 2) then "stay in" else "prune the pear";
```

<!-- note: «forecast: (integer)» No uses clause: the effect stops here. -->
<!-- note: «resume(millimetres)» This handler answers with a fixed number. -->

```typescript
shell module main exports main;

import Process from shell module standard/system;
import Weather, plan from shell module weather;

main: () => void uses Process
main = () => Process.print(forecast(0) + " / " + forecast(9) + "\n");

forecast: (integer) => string
forecast = (millimetres) => {
  try {
    return plan();
  } handle {
    on Weather.rain do () => resume(millimetres);
  }
};
```

```text
prune the pear / stay in
```

## 8. Testing every failure {#testing-every-failure}
Because a handler controls what each operation returns, a test can produce any failure on demand. With three desks that are free or full there are eight cases, few enough to try them all.

<figure class="drawing" data-drawing="every"></figure>

<!-- note: «reserve("flight")» Booking logic only. Nothing about failure or cleanup. -->

```typescript
shell module trip exports Desk, trip;

effect Desk {
  query full: (string) => boolean;
  mutation book: (string) => void;
  final giveUp: () => never;
}

trip: () => void uses Desk
trip = () => {
  reserve("flight");
  reserve("hotel");
  reserve("car");
};

reserve: (string) => void uses Desk
reserve = (what) => {
  if (Desk.full(what)) { Desk.giveUp(); }
  Desk.book(what);
};
```

<!-- note: «[], ["flight"]» Every combination of full desks. -->
<!-- note: «resume(contains» The test decides which desks are full. -->
<!-- note: «cancelled = held» Whatever is held and not cancelled counts as a failure. -->

```typescript
shell module main exports main;

import Process from shell module standard/system;
import Desk, trip from shell module trip;
import contains, filter, length from pure module standard/list;

main: () => void uses Process
main = () => {
  Process.print(check([
    [], ["flight"], ["hotel"], ["car"], ["flight", "hotel"],
    ["flight", "car"], ["hotel", "car"], ["flight", "hotel", "car"]
  ]) + "\n");
};

check: (List<List<string>>) => string
check = (ways) => {
  bad = filter(ways, (full) => leftOver(full) > 0);
  return `${length(ways)} ways tried, ${length(bad)} leave something booked`;
};

// how many bookings are left over when these desks are full
leftOver: (List<string>) => integer
leftOver = (full) => {
  mutable held = [];
  try {
    trip();
    return 0;
  } handle {
    on Desk.full do (what) => resume(contains(full, what));
    on Desk.book do (what) => {
      held = [what, ...held];
      return resume();
    };
    on Desk.giveUp do () => {
      cancelled = held;
      return length(held) - length(cancelled);
    };
  }
};
```

```text
8 ways tried, 0 leave something booked
```

## 9. Resuming only once {#resuming-only-once}
`resume` continues a paused function. Calling it twice would run the rest of that function twice, including its side effects, so a second call does not compile. [Running once](effects.html#running-once), [keeping `resume`](effects.html#keeping-resume)

<figure class="drawing" data-drawing="once"></figure>

<!-- note: «resume(2)» The second use of the same resume. -->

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

## 10. Module roles {#module-roles}
Every module is `pure`, `state` or `shell`. A `pure` module can import only `pure` ones, `state` can also import `state`, and `shell` can import anything. [Modules](modules.html)

<figure class="drawing" data-drawing="modules"></figure>

<!-- note: «import Process» A pure module reaching for a shell one. -->

```typescript
pure module main exports main;

import Process from shell module standard/system;   // error: a pure module cannot import standard/system, a shell module

main: () => void
main = () => {};
```

## 11. Tasks {#tasks}
`spawn` runs a call on another core and `await` collects the result. A task’s effects are performed where it is awaited, so their order does not depend on timing. [Tasks](concurrency.html)

<figure class="drawing" data-drawing="tasks"></figure>

```typescript
shell module jobs exports Log, work;

effect Log { mutation log: (string) => void; }

work: (string) => integer uses Log
work = (name) => {
  Log.log(name + " done");
  return 1;
};
```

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

```text
b done
a done
2
2 lines
```

## 12. Sharing out a list {#sharing-out-a-list}
`parallelMap` applies a function to each item of a list using every core, and keeps the order. `race` returns whichever task finishes first. That depends on timing, so it is an effect.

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

```text
253
```

## 13. A worked example {#a-worked-example}
Book a flight, a hotel and a car, or none of them. The booking is one `pure` module: it asks for what it needs through the `Desk` effect, and handles that effect itself in two ways, one that books and one that only plans.

<!-- note: «type Part» match on this cannot miss a part. -->
<!-- note: «effect Desk» Everything the booking needs from outside. -->
<!-- note: «on Desk.giveUp» Cancel whatever is already held. -->
<!-- note: «spawn reserve(Flight)» One task per part. -->
<!-- note: «return await» The bounds on Price guarantee the sum fits Total. -->

```typescript
pure module booking exports Part, Flight, Hotel, Car, name, booked, planned;

import contains, map from pure module standard/list;
import toString from pure module standard/number;
import await from pure module standard/task;

type Part = Flight | Hotel | Car;
type Price: Integer<0, 500>;
type Total: Integer<0, 1500>;

// what the booking needs from the outside, and nothing about how it happens
effect Desk {
  query full: (Part) => boolean;
  mutation book: (Part) => void;
  final giveUp: (Part) => never;
}

// books for real, and cancels what it holds if anything is full
booked: (List<string>) => List<string>
booked = (full) => {
  mutable held = [];
  mutable log = [];
  try {
    total = trip();
    return [...log, "All yours for $" + toString(total) + "."];
  } handle {
    on Desk.full do (part) => resume(contains(full, name(part)));
    on Desk.book do (part) => {
      held = [name(part), ...held];
      log = [...log, "Booked the " + name(part) + "."];
      return resume();
    };
    on Desk.giveUp do (part) => {
      cancelled = map(held, (other) => "Cancelled the " + other + ".");
      return [...log, "No " + name(part) + " left.", ...cancelled, "Nothing to pay."];
    };
  }
};

// the same trip, with a handler that books nothing
planned: () => List<string>
planned = () => {
  mutable log = [];
  try {
    total = trip();
    return [...log, "It would cost $" + toString(total) + "."];
  } handle {
    on Desk.full do (part) => resume(false);
    on Desk.book do (part) => {
      log = [...log, "Would book the " + name(part) + "."];
      return resume();
    };
    on Desk.giveUp do (part) => { return log; };
  }
};

// a task for each part of the trip, awaited in order
trip: () => Total uses Desk
trip = () => {
  flight = spawn reserve(Flight);
  hotel = spawn reserve(Hotel);
  car = spawn reserve(Car);
  return await(flight) + await(hotel) + await(car);
};

reserve: (Part) => Price uses Desk
reserve = (part) => {
  if (Desk.full(part)) { Desk.giveUp(part); }
  Desk.book(part);
  return price(part);
};

price: (Part) => Price
price = (part) => match part {
  Flight then 320
  Hotel then 450
  Car then 90
};

name: (Part) => string
name = (part) => match part {
  Flight then "flight"
  Hotel then "hotel"
  Car then "car"
};
```

```typescript
shell module main exports main;

import Process from shell module standard/system;
import booked from pure module booking;
import join from pure module standard/string;

main: () => void uses Process
main = () => { Process.print(join(booked(["car"]), "\n") + "\n"); };
```

```text
Booked the flight.
Booked the hotel.
No car left.
Cancelled the hotel.
Cancelled the flight.
Nothing to pay.
```

### The same module on a web page {#on-a-web-page}

The booking does not change. Another `pure` module holds the page's state and draws it, and `main` passes both to the [web UI library](ui.html).

<div class="demo" data-app="booking" data-file="screen.trl"></div>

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

The [reference pages](basics.html) cover what works today. The [language reference](https://github.com/scootfoundation/trellis-lang/blob/main/docs/reference.md) is the full design, [much of it unbuilt](limits.html). Also: [book search](books/), an app written in Trellis.
