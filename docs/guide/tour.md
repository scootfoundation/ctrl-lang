# A walk through Trellis

Nine stops, each with a little program you can run and change. In the drawings, the trellis is the code you wrote and the plant is that code running: a blossom is an operation, a pear is its answer, and red is only for what does not compile.

## 1. Plant something

A program starts at `main`. Values never change, and `|>` carries one through a row of functions. `uses Process` says that `main` reaches the outside world, here to print.

Below, each number is a stem. `filter` stops some of them, `map` doubles the rest, and `sum` gathers them into one answer.

<figure class="drawing" data-drawing="flow"></figure>

<!-- vary: n > «5|10|0») -->
```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { sum, map, filter } from pure module standard/list;
import { toString } from pure module standard/number;

double: (integer) => integer
double = n => n * 2;

main: () => void uses Process
main = () => {
  picked = [3, 12, 7, 20] |> filter((n) => n > 5) |> map(double);
  Process.print(toString(sum(picked)) + "\n");
};
```

```text
78
```

More in [Basics](basics.html).

## 2. Name every case

A union is one of several cases, and `match` has to cover them all. Click the boxed `+ //` to comment out the last arm: the compiler will not let you forget a fruit.

<figure class="drawing" data-drawing="match"></figure>

<!-- vary: «|// »Quince then -->
```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { toString } from pure module standard/number;

type Fruit = Apple(integer) | Pear(integer) | Quince;

use: (Fruit) => string
use = (fruit) => match fruit {
  Apple(count) then toString(count) + " apples for pressing"
  Pear(count) then toString(count) + " pears for the table"
  Quince then "quince for jam"
};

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

More on [records and unions](basics.html#records-and-unions).

## 3. Keep within bounds

`Integer<low, high>` is a whole number within bounds, and the compiler works out what arithmetic on it can give. The largest total here is the largest price times the largest quantity. Raise a bound until that passes 100, the top of `Money`, and `total` no longer compiles.

<figure class="drawing" data-drawing="checked"></figure>

<!-- vary: type Price: Integer<0, «20|30|10»>; -->
<!-- vary: type Quantity: Integer<0, «5|3»>; -->
```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { toString } from pure module standard/number;

type Price: Integer<0, 20>;
type Quantity: Integer<0, 5>;
type Money: Integer<0, 100>;

total: (Price, Quantity) => Money
total = (price, quantity) => price * quantity;

main: () => void uses Process
main = () => Process.print(toString(total(9, 3)) + "\n");
```

```text
27
```

More on [checked types](basics.html#checked-types).

## 4. Ask, and be answered

A function can stop to ask for something without saying who answers. That is an effect: `uses` lists what a function may ask, and the nearest `try` with a clause for it decides what happens. `resume` hands back the answer and lets the function carry on.

Here `counted` answers `work` three times. It has no clause for `Fail`, so that goes further down, to `main`. Change a boxed value and the drawing follows.

<figure class="drawing" data-drawing="run"></figure>

<!-- vary: Counter.add(«3|1|8»); -->
<!-- vary: Counter.add(«4|1|6»); -->
<!-- vary: Counter.current() > «5|9|2») -->
```typescript
shell module main exports { main };

import { Process } from shell module standard/system;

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
```

```text
too big
```

More on [effects](effects.html).

## 5. Same code, another gardener

`plan` asks how much rain there is, and cannot tell who is replying. A program can answer from a sensor, and a test can answer with whatever it wants to try. `plan` stays as it is.

The two trellises below are the same code. Only the answer differs, and so does the pear.

<figure class="drawing" data-drawing="gardeners"></figure>

<!-- vary: forecast(«0|2|8») + -->
<!-- vary: forecast(«9|1|3») + "\n" -->
```typescript
shell module main exports { main };

import { Process } from shell module standard/system;

effect Weather { query rain: () => integer; }

plan: () => string uses Weather
plan = () => if (Weather.rain() > 2) then "stay in" else "prune the pear";

forecast: (integer) => string
forecast = (millimetres) => {
  try {
    return plan();
  } handle {
    on Weather.rain do () => resume(millimetres);
  }
};

main: () => void uses Process
main = () => Process.print(forecast(0) + " / " + forecast(9) + "\n");
```

```text
prune the pear / stay in
```

More on [answering](effects.html#answering).

## 6. One blossom, one pear

`resume` is the rest of the paused function, and running it uses it up. The compiler rejects a second call, so nothing is ever done twice by accident.

<figure class="drawing" data-drawing="once"></figure>

<!-- vary: «resume(2);|// resume(2);»   // error: -->
```typescript
shell module main exports { main };

import { toString } from pure module standard/number;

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

## 7. Grow side by side

`spawn` starts a task on another core, and `await` waits for it. What a task asks for is performed by whoever awaits it, so a program does the same things in the same order however many cores there are.

<figure class="drawing" data-drawing="tasks"></figure>

<!-- vary: return «await(b) + await(a)|await(a) + await(b)»; -->

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { toString } from pure module standard/number;
import { await } from pure module standard/task;

effect Log { mutation log: (string) => void; }

work: (string) => integer uses Log
work = (name) => {
  Log.log(name + " done");
  return 1;
};

both: () => integer uses Log
both = () => {
  a = spawn work("a");
  b = spawn work("b");
  return await(b) + await(a);
};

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
```

```text
b done
a done
2
2 lines
```

`b` is awaited first, so its line comes first. Click the boxed code to swap them.

More on [tasks](concurrency.html).

## 8. Under glass

Every module has a role. A `pure` module is sheltered from the outside world, a `state` module holds a program's states and steps, and a `shell` module stands in the open. A module can import from its own shelter or a safer one.

<figure class="drawing" data-drawing="modules"></figure>

```typescript
pure module main exports { main };

import { Process } from shell module standard/system;   // error: a pure module cannot import standard/system, a shell module

main: () => void
main = () => {};
```

More on [modules](modules.html).

## 9. Out in the open

Here it all is in one real program, written in Trellis and compiled to WebAssembly. The car desk is full: book the trip, and watch what stop 4 showed put to work, cancelling what it already holds. `trip` itself is three lines that know nothing about it. **Only plan it** is stop 5: the same code, with a handler that books nothing.

<div class="demo" data-app="booking"></div>

That is the walk. Write something of your own in the [playground](playground.html), or [build Trellis](index.html#try-it) and grow it at home.
