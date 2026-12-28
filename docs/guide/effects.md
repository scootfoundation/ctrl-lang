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

<figure class="trace answers">
<div class="row head"><span><b>work</b> runs straight down</span><span></span><span>each line that asks is answered beside it</span><span>count</span></div>
<div class="row"><div><code>Counter.add(3);</code></div><div class="wire"><i>add 3</i><i>resume</i></div><div class="by"><code>count = count + n;</code><code>return resume();</code></div><div class="state">0 → 3</div></div>
<div class="row"><div><code>Counter.add(4);</code></div><div class="wire"><i>add 4</i><i>resume</i></div><div class="by"><code>count = count + n;</code><code>return resume();</code></div><div class="state">3 → 7</div></div>
<div class="row"><div><code>Counter.current()</code></div><div class="wire"><i>current</i><i>7</i></div><div class="by"><code>resume(count)</code></div><div class="state">7</div></div>
<div class="row leaves"><div><code>Fail.fail("too big")</code></div><div class="wire"><i>fail</i></div><div class="by"><small>Goes past counted to the handler in main:</small><code>Process.print(reason + "\n");</code></div><div class="state"></div></div>
<div class="row never"><div><code>return "ok";</code></div><div></div><div class="by"><small>Never runs. A final operation does not come back.</small></div><div></div></div>
</figure>

## Work after resume

`resume` returns what the rest of the `try` block gives, so a clause can carry on after it.

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;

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

<figure class="trace nested">
<div class="box">
<div class="line"><code>Log.log("one");</code><span>the first clause starts</span></div>
<div class="line"><code>rest = resume();</code><span>runs everything in the box below</span></div>
<div class="box">
<div class="line"><code>Log.log("two");</code><span>a second clause starts</span></div>
<div class="line"><code>rest = resume();</code><span>runs the box below</span></div>
<div class="box">
<div class="line"><code>return "done";</code><b>"done"</b></div>
</div>
<div class="line"><code>return rest + ", " + text;</code><b>"done, two"</b></div>
</div>
<div class="line"><code>return rest + ", " + text;</code><b>"done, two, one"</b></div>
</div>
<figcaption>Each <code>resume()</code> wraps the rest of the block inside its clause. Results come out from the inside, which is why the words appear in reverse.</figcaption>
</figure>

## Keeping resume

`resume` is a function value. It can be stored and called later. This task scheduler keeps each paused task and gives them turns.

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;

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

<figure class="trace scheduler">
<p><b>You are the scheduler.</b> Both tasks have started and paused. What is left of each one is now a value in the queue. Choose which to resume.</p>
<div class="lanes">
<div class="lane" data-task="a">
<strong>worker("a")</strong>
<div class="ran"><code>Process.print(name + " starts\n");</code></div>
<div class="held"><code>Yield.yield();</code></div>
<div class="rest"><code>Process.print(name + " ends\n");</code></div>
</div>
<div class="lane" data-task="b">
<strong>worker("b")</strong>
<div class="ran"><code>Process.print(name + " starts\n");</code></div>
<div class="held"><code>Yield.yield();</code></div>
<div class="rest"><code>Process.print(name + " ends\n");</code></div>
</div>
</div>
<pre class="said" aria-live="polite">a starts
b starts</pre>
<figcaption><code>run</code> always takes the front of the queue, so the program above resumes a, then b. Each can be resumed only once.</figcaption>
</figure>

A `pause` clause that drops `resume` without calling it ends the paused code, and what that code held is released.

## Running once

Calling `resume` uses up the paused code, so its type is `once`: a function that may be called at most one time. The compiler rejects a second use.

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

A value that holds a `once` function, such as a list of paused tasks, also runs once, and the compiler works this out from its type.

- Reading its name uses it, so it can be passed on or taken apart one time on each path.
- A function written inside cannot hold on to it.
- It cannot be kept in a `mutable`.
- A generic function can take one only if it uses its argument at most once. `map` and `filter` read their list repeatedly, so they cannot take a list of paused tasks.
- An ordinary function can be passed where a `once` function is wanted, but not the other way round.

## Effects of functions passed in

A type parameter can stand for effects, as `E` does above. `map`, `filter`, `fold` and `all` are written this way, so the function you give them may perform effects.

## Effects with type parameters

An effect can take types, so that one declaration and one handler serve any of them. A `uses` list names the types: `uses State<integer>`. Each `try` gives the effects it handles types of their own.

```typescript
shell module state exports { State, stateful };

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
shell module main exports { main };

import { Process } from shell module standard/system;
import { State, stateful } from shell module state;
import { toString } from pure module standard/number;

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

main: () => void uses Process
main = () => {
  Process.print(toString(stateful(0, () => count(3))) + "\n");
  Process.print(stateful("hello", () => greet()) + "\n");
};
```

```text
3
hello!
```

## Operations with type parameters

An operation can take types of its own. Each place that performs it chooses them, and the clause has to work for any.

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { toString } from pure module standard/number;

effect Choose { query pick<T>: (T, T) => T; }

report: () => string uses Choose
report = () => Choose.pick("tea", "coffee") + " x " + toString(Choose.pick(1, 2));

main: () => void uses Process
main = () => {
  try {
    Process.print(report() + "\n");
  } handle {
    on Choose.pick do (first, second) => resume(second);
  }
};
```

```text
coffee x 2
```

The clause cannot look inside a `T`: it can pass it on, store it in a list or give it back. It has to end by calling `resume`, unless the operation is `final`.
