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

Every path through a `query` or `mutation` clause has to call or keep `resume`. Binding it to a local name is neither, however it is wrapped: the local has to be read on every path, as `resume` would be. So do the names a `match` takes from a value holding it. Passing it to a function counts, even to one that ignores it. A `return` that does neither is refused wherever it is, and so is a `try` in the clause that has not resumed and whose own clauses can carry on. The right side of `&&` and `||` does not always run, so a `resume` there does not count.

## Answering

`resume(value)` gives the operation its answer. A clause can change a `mutable` around the `try`, which is how state is kept.

Below, `counted` answers `work` three times. It has no clause for `Fail`, so that goes further down, to `main`. Change a boxed value to see what happens.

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

## Work after resume

`resume` returns what the rest of the `try` block gives, so a clause can carry on after it.

```typescript
shell module main exports main;

import Process from shell module standard/system;

effect Log { mutation log: (string) => void; }

main: () => void uses Process
main = () => {
  Process.print(traced() + "\n");
};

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
```

```text
done, two, one
```

## Keeping resume

`resume` is a function value. It can be stored and called later. This task scheduler keeps each paused task and gives them turns.

```typescript
shell module main exports main;

import Process from shell module standard/system;

effect Yield { pause yield: () => void; }

type Step<E> = Done | Paused(once () => Step<E> uses E);

type Task<E>: () => void uses {Yield, E};

main: () => void uses Process
main = () => {
  run([start(() => worker("a")), start(() => worker("b"))]);
};

run<E>: (List<Step<E>>) => void uses E
run = (queue) => match queue {
  []              then {}
  [step, ...rest] then match step {
    Done         then run(rest)
    Paused(work) then run([...rest, work()])
  }
};

start<E>: (Task<E>) => Step<E> uses E
start = (task) => {
  try {
    task();
    return Done;
  } handle {
    on Yield.yield do () => Paused(resume);
  }
};

worker: (string) => void uses {Yield, Process}
worker = (name) => {
  Process.print(name + " starts\n");
  Yield.yield();
  Process.print(name + " ends\n");
};
```

```text
a starts
b starts
a ends
b ends
```

A type alias given effects by name, such as `Task<Process>`, means the same as the type written out. A function of that type is handed the handler for each effect where it is called.

A `pause` clause that drops `resume` without calling it ends the paused code, and what that code held is released.

Where any clause of a `try` that is not `final` does something other than end by calling `resume`, such as keeping it, dropping it or working after it, no clause of that `try` can use an effect with a `final` operation, or an effect parameter, which may stand for one, unless the `try` block uses it too. Otherwise a `final` operation could leave through a `resume` whose type does not say so.

Calling a kept `resume` hands the paused code the handlers in force where the call is made. Its type says which it takes: the effects that the `try` block uses and that the `try` does not handle, and those its clauses use. So a clause that keeps `resume` can use an effect that the block does not, and the type that holds `resume` has to name it too.

<!-- note: «uses {Where, Process}» What calling it takes a handler for. -->
<!-- note: «under("second", work)» The rest of the job asks this call's handler. -->
```typescript
shell module main exports main;

import Process from shell module standard/system;

effect Yield { pause yield: () => void; }
effect Where { query name: () => string; }

type Step = Done | Paused(once () => Step uses {Where, Process});

main: () => void uses Process
main = () => {
  match under("first", start) {
    Done          then {}
    Paused(work)  then { under("second", work); }
  };
};

under: (string, once () => Step uses {Where, Process}) => Step uses Process
under = (place, work) => {
  try {
    return work();
  } handle {
    on Where.name do () => resume(place);
  }
};

start: () => Step uses {Where, Process}
start = () => {
  try {
    job();
    return Done;
  } handle {
    on Yield.yield do () => Paused(resume);
  }
};

job: () => void uses {Yield, Where, Process}
job = () => {
  Process.print(Where.name() + "\n");
  Yield.yield();
  Process.print(Where.name() + "\n");
};
```

```text
first
second
```

The operations that the paused code performs go to those handlers until the call returns, and so do the ones its clauses perform when they run in that time. A `final` operation leaves the `try` around the call. A handler that the paused code set up itself stays with it, and a clause that calls `resume(x)` itself changes no handlers.

An effect that came in as a type parameter, such as `E` in `Step<E>`, is not named in the type of `resume`, so the paused code keeps the handler that was there when its `try` began. Where the `try` that owns that handler has ended, a clause that only ends by calling `resume` still answers. A clause that keeps or drops `resume`, or works after it, needs its `try`: the operation then stops the program with `an operation was performed after its try had ended`, and a `final` operation with `a final operation had no handler left`. The compiler does not refuse this.

## Running once

Calling `resume` uses up the paused code, so its type is `once`: a function that may be called at most one time. The compiler rejects a second use.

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

A value that holds a `once` function, such as a list of paused tasks, also runs once, and the compiler works this out from its type.

- Reading its name uses it, so it can be passed on or taken apart one time on each path.
- A function written inside cannot hold on to it.
- It cannot be kept in a `mutable`.
- A generic function can take one only if it uses its argument at most once. `map` and `filter` read their list repeatedly, so they cannot take a list of paused tasks.
- An operation with type parameters can be given one only if every clause the program has for it uses that argument at most once, since where it is performed does not say which clause will answer.
- An ordinary function can be passed where a `once` function is wanted, but not the other way round.

## Effects of functions passed in

A type parameter can stand for effects, as `E` does above. `map`, `filter`, `fold` and `all` are written this way, so the function you give them may perform effects.

## Effects with type parameters

An effect can take types, so that one declaration and one handler serve any of them. A `uses` list names the types: `uses State<integer>`. Each `try` gives the effects it handles types of their own. The types stay with the effect where it is a type's effect argument, as in `Task<State<integer>>`.

```typescript
shell module state exports State, stateful;

effect State<S> {
  query get: () => S;
  mutation put: (S) => void;
}

stateful<S, A, E>: (S, () => A uses {State<S>, E}) => A uses E
stateful = (initial, action) => {
  mutable current = initial;
  try {
    return action();
  } handle {
    on State.get do () => resume(current);
    on State.put do (next) => {
      current = next;
      return resume();
    };
  }
};
```

```typescript
shell module main exports main;

import Process from shell module standard/system;
import State, stateful from shell module state;
import toString from pure module standard/number;

main: () => void uses Process
main = () => {
  Process.print(toString(stateful(0, () => count(3))) + "\n");
  Process.print(stateful("hello", () => greet()) + "\n");
};

count: (integer) => integer uses State<integer>
count = (left) => {
  if (left == 0) { return State.get(); }
  State.put(State.get() + 1);
  return count(left - 1);
};

greet: () => string uses State<string>
greet = () => {
  State.put(State.get() + "!");
  return State.get();
};
```

```text
3
hello!
```

## Operations with type parameters

An operation can take types of its own. Each place that performs it chooses them, and the clause has to work for any.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;

effect Choose { query pick<T>: (T, T) => T; }

main: () => void uses Process
main = () => {
  try {
    Process.print(report() + "\n");
  } handle {
    on Choose.pick do (first, second) => resume(second);
  }
};

report: () => string uses Choose
report = () => Choose.pick("tea", "coffee") + " x " + toString(Choose.pick(1, 2));
```

```text
coffee x 2
```

The clause cannot look inside a `T`: it can pass it on, store it in a list or give it back. It has to end by calling `resume`, unless the operation is `final`.
