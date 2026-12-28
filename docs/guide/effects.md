# Effects

An effect is a set of operations. Code performs an operation, and the nearest `try` with a clause for it decides what happens. A function says which effects it performs with `uses`, and the compiler checks it.

Each operation is one of four kinds:

| Kind | Meaning | What a clause may do |
| --- | --- | --- |
| `query` | Ask without changing anything | Call or keep `resume` |
| `mutation` | Change something | Call or keep `resume` |
| `pause` | Others may run first | Call, keep or drop `resume` |
| `final` | Stop here | No `resume`: the clause's result is the result of the `try` |

A `try` must be the last thing in a function body, and it must have a clause for every operation of the effects it handles.

## Answering

`resume(value)` gives the operation its answer. A clause can change a `mutable` around the `try`, which is how state is kept.

```typescript
shell module main exports { main };

import { Process } from module system;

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

<div class="walkthrough" data-name="counter"></div>

## Work after resume

`resume` returns what the rest of the `try` block gives, so a clause can carry on after it.

```typescript
shell module main exports { main };

import { Process } from module system;

effect Log { mutation log: (string) => void; }

traced: () => string
traced = () => {
  try {
    Log.log("one");
    Log.log("two");
    return "done";
  } handle {
    on Log.log do (text) => {
      rest = resume();
      return rest + ", " + text;
    };
  }
};

main: () => void uses Process
main = () => {
  Process.print(traced() + "\n");
};
```

```text
done, two, one
```

<div class="walkthrough" data-name="traced"></div>

## Keeping resume

`resume` is a function value. It can be stored and called later. This task scheduler keeps each paused task and gives them turns.

```typescript
shell module main exports { main };

import { Process } from module system;

effect Yield { pause yield: () => void; }

type Step<E> = Done | Paused(once () => Step<E> uses E);

type Task<E>: () => void uses {Yield, E};

start<E>: (Task<E>) => Step<E> uses E
start = (task) => {
  try {
    task();
    return Done;
  } handle {
    on Yield.yield do () => Paused(resume);
  }
};

run<E>: (List<Step<E>>) => void uses E
run = (queue) => match queue {
  []              then {}
  [step, ...rest] then match step {
    Done         then run(rest)
    Paused(work) then run([...rest, work()])
  }
};

worker: (string) => void uses {Yield, Process}
worker = (name) => {
  Process.print(name + " starts\n");
  Yield.yield();
  Process.print(name + " ends\n");
};

main: () => void uses Process
main = () => {
  run([start(() => worker("a")), start(() => worker("b"))]);
};
```

```text
a starts
b starts
a ends
b ends
```

<div class="walkthrough" data-name="scheduler"></div>

A `pause` clause that drops `resume` without calling it ends the paused code, and what that code held is released.

## Running once

Calling `resume` uses up the paused code, so its type is `once`: a function that may be called at most one time. The compiler rejects a second use.

```typescript
shell module main exports { main };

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

A value that holds a `once` function, such as a list of paused tasks, also runs once, and the compiler works this out from its type.

- Reading its name uses it, so it can be passed on or taken apart one time on each path.
- A function written inside cannot hold on to it.
- It cannot be kept in a `mutable`.
- A generic function can take one only if it uses its argument at most once. `map` and `filter` read their list repeatedly, so they cannot take a list of paused tasks.
- An ordinary function can be passed where a `once` function is wanted, but not the other way round.

## Effects of functions passed in

A type parameter can stand for effects, as `E` does above. `map`, `filter`, `fold` and `all` are written this way, so the function you give them may perform effects.
