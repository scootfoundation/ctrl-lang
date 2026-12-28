# Tasks

`spawn` starts a task, and `await` waits for what it gives. A compiled program shares tasks out among the cores of the machine.

A program does the same things in the same order however many cores there are, unless it uses [`race`](#race). Only how long it takes changes.

## Spawn and await

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { toString } from pure module standard/number;
import { await } from pure module standard/task;

sumTo: (integer, integer) => integer
sumTo = (n, total) => if (n == 0) then total else sumTo(n - 1, total + n);

both: () => integer
both = () => {
  small = spawn sumTo(1000, 0);
  large = spawn sumTo(1000000, 0);
  return await(small) + await(large);
};

main: () => void uses Process
main = () => {
  Process.print(toString(both()) + "\n");
};
```

```text
500001000500
```

- `spawn` is written before a call, and gives a `Task`.
- A task is awaited at most once, and a function inside cannot hold on to it. It can be returned, or kept in a list.

Values never change, so a task can read any value. There are no locks.

## Dropped tasks

A task that is dropped without being awaited is cancelled, as dropping `resume` cancels paused code. Whatever it had still to do outside itself never happens. So there is nothing to close: a function that returns early, or that a `final` operation passes through, leaves no work behind it that can be seen.

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { toString } from pure module standard/number;
import { await } from pure module standard/task;

answer: () => integer uses Process
answer = () => {
  Process.print("asked\n");
  return 42;
};

maybe: (boolean) => integer uses Process
maybe = (wanted) => {
  task = spawn answer();
  if (wanted) { return await(task); }
  return 0;
};

main: () => void uses Process
main = () => {
  Process.print(toString(maybe(false)) + "\n");
  Process.print(toString(maybe(true)) + "\n");
};
```

```text
0
asked
42
```

A `spawn` whose task nothing keeps, written as a statement of its own, does not compile.

## Effects in tasks

A task can perform effects. When the handler is outside the task, **whoever awaits the task performs the operation for it**, at the `await`. So a handler runs on one thread, one operation at a time, and can change a `mutable` as usual.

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

`b` is awaited first, so its line comes first. Click the boxed code to swap them. Printing is an effect too, so what a task prints appears when it is awaited.

A task that performs something waits for the answer. Tasks that only compute run at the same time, and tasks that perform often mostly take turns.

A `final` operation such as `Fail.fail` unwinds from the `await`, and the tasks dropped on the way are cancelled. Of several failures, the first to be awaited wins.

## parallelMap

`parallelMap` is `map` with the items shared out among the cores. The result is in the order of the list, and so is whatever the function performs.

You do not need it for a function with no effects. A `map` over one times itself, and shares what is left of a long list among the cores when there is enough work left to be worth it. It gives the same result either way. Use `parallelMap` when the function performs something, or to share out a few long jobs: `map` leaves alone a list of 256 items or fewer, one whose first items are quick, and a function that calls nothing.

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { toString } from pure module standard/number;
import { parallelMap } from pure module standard/task;
import { sum } from pure module standard/list;

collatz: (integer, integer) => integer
collatz = (n, steps) => {
  if (n == 1) { return steps; }
  if (n % 2 == 0) { return collatz(n / 2, steps + 1); }
  return collatz(3 * n + 1, steps + 1);
};

main: () => void uses Process
main = () => {
  steps = parallelMap([6, 7, 27, 97], (n) => collatz(n, 0));
  Process.print(toString(sum(steps)) + "\n");
};
```

```text
253
```

## awaitAll

`awaitAll` takes a list of tasks and gives their values, in the order of the list.

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { toString } from pure module standard/number;
import { awaitAll } from pure module standard/task;
import { sum } from pure module standard/list;

square: (integer) => integer
square = (n) => n * n;

main: () => void uses Process
main = () => {
  values = awaitAll([spawn square(2), spawn square(3), spawn square(4)]);
  Process.print(toString(sum(values)) + "\n");
};
```

```text
29
```

A list of tasks runs once, as a task does, so `map` and the like cannot read it.

## race

`race` gives the value of the first task in a list to end, and drops the others. Which one that is depends on timing, so a function that calls it `uses Concurrent`. `race` and `Concurrent` are in the shell module `standard/race`.

A test says who wins with its own handler, and then only that task is run for:

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { race, Concurrent } from shell module standard/race;

fetch: (string) => string uses Process
fetch = (place) => {
  Process.print("asked " + place + "\n");
  return place + " answered";
};

quickest: () => string uses {Process, Concurrent}
quickest = () => race([spawn fetch("near"), spawn fetch("far")]);

main: () => void uses Process
main = () => {
  try {
    Process.print(quickest() + "\n");
  } handle {
    on Concurrent.winner do (count) => resume(1);
  }
};
```

```text
asked far
far answered
```

`winner` is given the number of tasks. It answers with the position of the one that wins, or `-1` to let them run for it, which is what happens without a handler. Then the program performs what the tasks ask for as they ask, so the tasks that lose may have done some of their work outside themselves.

## How many threads

A program takes one thread for each core. Set `TRELLIS_THREADS` to change how many run tasks beside the program's own, and to `0` to run every task where it is awaited.

In the browser, a program has one thread, so tasks run where they are awaited, and the first task of a `race` wins. The same is so with `TRELLIS_THREADS` at `0`. A `race` starts more threads if its tasks need them to run at once, up to 63.

## Not built yet

- Timers and channels.
- Tasks that wait for input or output at the same time. Since whoever awaits a task performs its effects, two tasks cannot overlap their waiting. So `race` is for racing computations.
- Cancelling stops a task the next time it performs something. One that only computes runs to its end, on a thread of its own, though nothing waits for it.
