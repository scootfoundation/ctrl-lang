# Why Trellis?

Bugs hide where programs touch the world: in the failure nobody tried. So in Trellis **every side effect is in the type**, you choose what answers it, and you can test every way it goes.

<p class="actions"><a class="primary" href="#modules-and-functions">Start</a> <a href="playground.html">Playground</a></p>

Edit and run anything below; the first run downloads the compiler, about 25 MB. In drawings, the trellis is your code and the plant is it running: blossoms are operations, pears are answers, red does not compile.

## 1. Modules and functions {#modules-and-functions}

**Why:** a file should show what it offers and needs. A program is a folder of modules and starts at `main`. Each module declares a role and its exports. A function is a type line, then a definition. Values are fixed unless marked `mutable`.

<!-- vary: greet("«Ada|Grace»") -->
```typescript
shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;

main: () => void uses Process
main = () => {
  mutable count = 2;
  count = count + 1;
  Process.print(greet("Ada") + " " + toString(count) + " new " + plural(count) + ".\n");
};

greet: (string) => string
greet = (name) => `Hello ${name}, you have`;

plural: (integer) => string
plural = (count) => if (count == 1) then "message" else "messages";
```

```text
Hello Ada, you have 3 new messages.
```

## 2. Pure functions {#pure-functions}

**Why:** pure code can be tested by calling it. No `uses` in the type means same inputs, same answer. `|>` chains calls.

[Basics](basics.html)

<figure class="drawing" data-drawing="flow"></figure>

<!-- vary: n > «5|10|0») -->
```typescript
shell module main exports main;

import Process from shell module standard/system;
import sum, map, filter from pure module standard/list;
import toString from pure module standard/number;

main: () => void uses Process
main = () => {
  picked = [3, 12, 7, 20] |> filter((n) => n > 5) |> map(double);
  Process.print(toString(sum(picked)) + "\n");
};

double: (integer) => integer
double = n => n * 2;
```

```text
78
```

## 3. Unions and exhaustive matching {#unions-and-exhaustive-matching}

**Why:** forgotten cases are bugs. `match` must cover every case of a union. Click `+ //` to drop one.

Records name fields, and `{ ...record, field: value }` copies with a change. [More](basics.html#records-and-unions)

<figure class="drawing" data-drawing="match"></figure>

<!-- vary: «|// »Quince then -->
```typescript
shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;

type Fruit = Apple(integer) | Pear(integer) | Quince;

main: () => void uses Process
main = () => {
  Process.print(use(Pear(4)) + "\n");
  Process.print(use(Quince) + "\n");
};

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

## 4. Bounded integers {#bounded-integers}

**Why:** catch out-of-range values at compile time. The compiler works out what arithmetic can produce. Raise a bound until `total` can pass 100.

[Checked types](basics.html#checked-types)

<figure class="drawing" data-drawing="checked"></figure>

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

## 5. Effects in types {#effects-in-types}

**Why:** hidden side effects go untested. Every effect a function can cause is in its type, after `uses`, and so in its callers' types. Click the box to slip a `print` into `double`.

Only `trusted` modules may [call C](native.html) without listing it.

<!-- vary: «|Process.print("psst\\n"); »return n * 2; -->
```typescript
shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;

main: () => void uses Process
main = () => report(21);

report: (integer) => void uses Process
report = (n) => Process.print(toString(double(n)) + "\n");

double: (integer) => integer
double = (n) => {
  return n * 2;
};
```

```text
42
```

## 6. Effect handlers {#effect-handlers}

**Why:** separate asking from doing. The nearest `try` answers, and must cover every operation. `resume` continues the caller.

`work` uses `{Counter, Fail}`. `counted` handles `Counter`, leaving `Fail` for `main`. [Effects](effects.html)

<figure class="drawing" data-drawing="run"></figure>

<!-- vary: Counter.add(«3|1|8»); -->
<!-- vary: Counter.add(«4|1|6»); -->
<!-- vary: Counter.current() > «5|9|2») -->
```typescript
shell module main exports main;

import Process from shell module standard/system;

effect Counter {
  query current: () => integer;
  mutation add: (integer) => void;
}

effect Fail { final fail: (string) => never; }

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

## 7. Swapping handlers {#swapping-handlers}

**Why:** test code without changing it. The caller picks the handler. `forecast` handles everything `plan` asks, so it is pure to its callers.

<figure class="drawing" data-drawing="gardeners"></figure>

<!-- vary: forecast(«0|2|8») + -->
<!-- vary: forecast(«9|1|3») + "\n" -->
```typescript
shell module main exports main;

import Process from shell module standard/system;

effect Weather { query rain: () => integer; }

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

plan: () => string uses Weather
plan = () => if (Weather.rain() > 2) then "stay in" else "prune the pear";
```

```text
prune the pear / stay in
```

## 8. Testing every failure {#testing-every-failure}

**Why:** bugs hide in failures nobody tried. A test is just a handler. `check` tries all eight ways three desks can be full.

Click `held` to forget to cancel.

<figure class="drawing" data-drawing="every"></figure>

<!-- vary: cancelled = «held|[]»; -->
```typescript
shell module main exports main;

import Process from shell module standard/system;
import contains, filter, length from pure module standard/list;
import toString from pure module standard/number;

effect Desk {
  query full: (string) => boolean;
  mutation book: (string) => void;
  final giveUp: () => never;
}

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

```text
8 ways tried, 0 leave something booked
```

## 9. Resuming only once {#resuming-only-once}

**Why:** running code twice could pay twice. A second `resume` does not compile.

[Running once](effects.html#running-once), [keeping `resume`](effects.html#keeping-resume)

<figure class="drawing" data-drawing="once"></figure>

<!-- vary: «resume(2);|// resume(2);»   // error: -->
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

**Why:** know what a file can do before reading it. `pure` imports only `pure`, `state` adds `state`, and `shell` can import anything.

[Modules](modules.html)

<figure class="drawing" data-drawing="modules"></figure>

```typescript
pure module main exports main;

import Process from shell module standard/system;   // error: a pure module cannot import standard/system, a shell module

main: () => void
main = () => {};
```

## 11. Tasks {#tasks}

**Why:** use several cores without changing results. `spawn` starts a task and `await` waits. A task's effects happen where it is awaited, so their order is fixed.

`b` is awaited first. Click the boxed code to swap.

<figure class="drawing" data-drawing="tasks"></figure>

<!-- vary: return «await(b) + await(a)|await(a) + await(b)»; -->
```typescript
shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;
import await from pure module standard/task;

effect Log { mutation log: (string) => void; }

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

## 12. Sharing out a list {#sharing-out-a-list}

**Why:** most parallel work is one function over a list. `parallelMap` does that on every core, keeping order. `race` takes the first task to finish, and is an effect because timing decides it.

[Tasks](concurrency.html)

<!-- vary: [6, 7, 27, «97|871»] -->
```typescript
shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;
import parallelMap from pure module standard/task;
import sum from pure module standard/list;

main: () => void uses Process
main = () => {
  steps = parallelMap([6, 7, 27, 97], (n) => collatz(n, 0));
  Process.print(toString(sum(steps)) + "\n");
};

collatz: (integer, integer) => integer
collatz = (n, steps) => {
  if (n == 1) { return steps; }
  if (n % 2 == 0) { return collatz(n / 2, steps + 1); }
  return collatz(3 * n + 1, steps + 1);
};
```

```text
253
```

## 13. A worked example {#a-worked-example}

**Why:** these features pay off together. Book a flight, hotel and car, or nothing.

- `Part` is a union, and prices are bounded.
- `trip` only asks. One handler books and cancels, another only plans.
- Each part is its own task, and the order is still fixed.
- The module is `pure`.

Click the boxed desk to choose what is full.

```typescript
pure module booking exports booked, planned;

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

<!-- vary: booked(["«car|hotel|flight|none»"]) -->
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

A `pure` module draws the page, and `main` hands it to the [web UI library](ui.html): the only code that touches the world.

<div class="demo" data-app="booking" data-file="booking.trl"></div>

## Try it

Needs clang. Only tried on x86-64 Linux.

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
