# A walk through Trellis

A program does two kinds of work. It decides things, and it touches the world: it prints, saves, books and sends. Mistakes in the first are easy to catch, because you can run a decision as often as you like. Mistakes in the second hide in the failure nobody tried.

Trellis is built on keeping the two apart, and it does that with types. A function's type says what it takes, what it gives and every effect it can let out. The compiler checks all three, so you can understand what a function does from its type, and decide what to do about each effect. Whatever answers an effect has to answer all of it. That makes it practical to try every way a program can go, and correct programs come from that.

Each stop is one feature and why it is there, building to one program that uses them together. Every program here can be run and changed. In the drawings, the trellis is the code you wrote and the plant is that code running: a blossom is an operation, a pear is its answer, and red is only for what does not compile.

## 1. Modules, values and functions {#modules-values-and-functions}

A program is a folder of modules, and starts at `main`. The first line of a module says its role, its name and what it exports, and then it imports what it uses. A top-level function has a type line followed by its definition.

Names are bound once, so a value you have read cannot change under you. Where something really does change, `mutable` says so. `if` is an expression, and text in backticks can hold values.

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

Pure functions are here so that most of a program can be trusted and tested by calling it. Most of a program is deciding things, and deciding needs nothing from the outside world. Code like that is pure: give it the same values and it gives the same answer, today and in a test. `double` is pure, and its type shows it: `(integer) => integer` and nothing after. A program starts at `main`, values never change, and `|>` carries one through a row of functions. `uses Process` says that `main` reaches the outside world, here to print.

Below, each number is a stem. `filter` stops some of them, `map` doubles the rest, and `sum` gathers them into one answer.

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

More in [Basics](basics.html).

## 3. Unions and exhaustive matching {#unions-and-exhaustive-matching}

With functions in hand, the next job is describing what they work on. A record names its fields, and `{ ...record, field: value }` makes a changed copy. A union is one of several cases.

Forgotten cases are a common bug, so the compiler looks for them. A union is one of several cases, such as the fruit here, and `match` has to cover them all. Click the boxed `+ //` to comment out the last arm: the compiler will not let you forget a fruit.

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

More on [records and unions](basics.html#records-and-unions).

## 4. Bounded integers {#bounded-integers}

Bounds are part of a type so that a value out of range is a mistake you find when compiling, and pure code is never handed nonsense. `Integer<low, high>` is a whole number within bounds, and the compiler works out what arithmetic on it can give. The largest total here is the largest price times the largest quantity. Raise a bound until that passes 100, the top of `Money`, and `total` no longer compiles.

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

More on [checked types](basics.html#checked-types).

## 5. Effects in types {#effects-in-types}

Types have said what values are. They also say what a function does. A hidden side effect is one nobody tests or plans for. Sooner or later a program has to print, save or send, and in Trellis those they are part of a function's type: whatever it can let out is listed after `uses`. A function that calls it lets the same things out, so it has to list them too. Click the boxed space to slip a `print` into `double`, whose type lists nothing.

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

So a type line tells you everything a function can do to the world, without reading its body or anything it calls:

| Type | What it can do |
| --- | --- |
| `(integer) => integer` | Work out a number |
| `(integer) => void uses Process` | Also reach the command line, say to print |
| `() => void uses {Desk, Process}` | Also ask a booking desk |

The one exception is a module marked `trusted`, which may [call C](native.html) without listing it, and says so on its first line.

More on [effects](effects.html).

## 6. Effect handlers {#effect-handlers}

Handlers exist to keep asking for something apart from doing it, so one place decides what happens. A function says what it needs, and the nearest `try` with a clause for it decides what happens. It has to have a clause for every operation of the effect, so no request goes unanswered. Handling an effect also takes it out of the type, so the types show how far up each request travels. `resume` hands back the answer and lets the function carry on.

Here `work` is typed `uses {Counter, Fail}`. `counted` answers `Counter` three times, so its own type says only `uses Fail`. `Fail` goes further down, to `main`, which handles it. Change a boxed value and the drawing follows.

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

More on [effects](effects.html).

## 7. Swapping handlers {#swapping-handlers}

Because the handler is chosen by the caller, code can be tested without changing it or faking the world around it. `plan` asks how much rain there is, and cannot tell who is replying. A program can answer from a sensor, and a test can answer with whatever it wants to try. `plan` stays as it is, so what you test is what runs. `forecast` handles everything `plan` asks, so its type has no `uses` at all: to its callers it is pure.

The two trellises below are the same code. Only the answer differs, and so does the pear.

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

More on [answering](effects.html#answering).

## 8. Testing every failure {#testing-every-failure}

The worst bugs live in the failure nobody tried. Since a handler decides what each request does, a test can play the outside world and be as unlucky as it likes. Three desks can each be free or full, which makes eight ways for a booking to go. `check` tries all of them, and counts the ways that leave something booked when the trip fails.

Click the boxed `held` to forget to cancel, and see how many it catches.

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

The types say this is safe to run: `leftOver` has no `uses`, so whatever `trip` asks for stays inside it. No desk was called and nothing was faked, because the test is one more handler.

## 9. Resuming only once {#resuming-only-once}

Running the rest of a function twice could book or pay twice. `resume` is the rest of the paused function, and running it uses it up. The compiler rejects a second call, so a paused piece of work never runs twice by accident.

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

More on [running once](effects.html#running-once), and on [keeping `resume`](effects.html#keeping-resume) to run later.

## 10. Module roles {#module-roles}

Roles let you see what a whole file may do before reading it. Types manage effects one function at a time, and roles do it for whole files: the line between deciding and doing is written at the top of each one. A `pure` module is sheltered from the outside world, a `state` module holds a program's states and steps, and a `shell` module stands in the open. A module can import from its own shelter or a safer one.

<figure class="drawing" data-drawing="modules"></figure>

```typescript
pure module main exports main;

import Process from shell module standard/system;   // error: a pure module cannot import standard/system, a shell module

main: () => void
main = () => {};
```

More on [modules](modules.html).

## 11. Tasks {#tasks}

Effects stay predictable even on several cores. Tasks are for using several cores without the results changing from run to run. `spawn` starts a task on another core, and `await` waits for it. A task's effects don't disappear into another thread: they are performed by whoever awaits it, and show in that function's type. So a program does the same things in the same order however many cores there are.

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

`b` is awaited first, so its line comes first. Click the boxed code to swap them.

More on [tasks](concurrency.html).

## 12. Sharing out a list {#sharing-out-a-list}

Most parallel work is the same function over many values, so `parallelMap` does that without any tasks to manage. The results come back in the order of the list.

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

`race` gives the first of several tasks to end. Since timing decides that, it is an effect, and a test can say who wins. More on [tasks](concurrency.html).

## 13. A worked example {#a-worked-example}

A booking has to reserve a flight, a hotel and a car, and leave nothing behind if any of them is full. This is where the features earn their keep together.

- **Layout:** one `pure` module holds every decision, laid out from the most important code to the least.
- **Types:** `Part` is a union, so `match` cannot forget one, and the bounds on `Price` and `Total` are checked.
- **Effects:** `trip` only asks. One handler books and cancels, another only plans, and both are inside the module, so to its callers it is pure.
- **Concurrency:** each part is reserved in its own task. The requests happen where the tasks are awaited, so the log is the same on every run.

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

Putting it on screen needs no change to the booking. A second `pure` module turns a state into a page and a message into the next state, and `main` hands both to the [web UI library](ui.html). It is the only line of the program that meets the outside world. **Only plan it** runs the same `trip` with the other handler.

<div class="demo" data-app="booking" data-file="booking.trl"></div>

That is the tour. Write something of your own in the [playground](playground.html), or [build Trellis](index.html#try-it) on your machine.
