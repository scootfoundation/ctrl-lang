# Tasks

`spawn` starts a task, and `await` waits for what it gives. A compiled program shares tasks out among the cores of the machine.

A task does the same things in the same order however many cores there are. Only how long the program takes changes.

## Scope and spawn

Tasks are spawned inside a `scope`. The scope ends only when every task spawned in it has ended, and `return` gives its value.

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { toString } from pure module standard/number;
import { await } from pure module standard/task;

sumTo: (integer, integer) => integer
sumTo = (n, total) => if (n == 0) then total else sumTo(n - 1, total + n);

both: () => integer
both = () => scope {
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

- `spawn` is written in the scope itself, not in a function inside it.
- A task is awaited at most once, and stays where it was spawned: a function cannot hold on to it.
- A task that is never awaited is still waited for when the scope ends.
- `cancel(task)` gives a task up. Whatever it had still to do outside itself does not happen.

Values never change, so a task can read any value. There are no locks.

## Effects in tasks

A task can perform effects. When the handler is outside the task, **whoever awaits the task performs the operation for it**, at the `await`. So a handler runs on one thread, one operation at a time, and can change a `mutable` as usual.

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
both = () => scope {
  a = spawn work("a");
  b = spawn work("b");
  second = await(b);
  return await(a) + second;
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

`b` is awaited first, so its line comes first. Printing is an effect too, so what a task prints appears when it is awaited.

A task that performs something waits for the answer. Tasks that only compute run at the same time, and tasks that perform often mostly take turns.

A `final` operation such as `Fail.fail` unwinds from the `await`, and the other tasks of the scope are cancelled.

## parallelMap

`parallelMap` is `map` with the items shared out among the cores. The result is in the order of the list, and so is whatever the function performs.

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

## How many threads

A program takes one thread for each core. Set `CTRL_THREADS` to change how many run tasks beside the program's own, and to `0` to run every task where it is awaited.

In the browser, a program has one thread, so tasks run where they are awaited.

## Not built yet

- Timers, channels and `race`.
- Tasks that wait for input or output at the same time. Since whoever awaits a task performs its effects, two tasks cannot overlap their waiting.
- Cancelling stops a task the next time it performs something. One that only computes runs to its end, and the scope waits for it.
