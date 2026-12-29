# Standard modules

No function is available without an import. The ones that come with Trellis are in modules whose names start `standard/`, and your own modules cannot use such a name. Those in `standard/task` are on the [Tasks](concurrency.html) page. `standard/system`, `standard/browser`, `standard/race`, `standard/random` and `standard/time` are `shell` modules, and the rest are `pure`. Types such as `List`, `Map` and `Option`, and their cases, need no import.

| Module | Function | What it gives |
| --- | --- | --- |
| `standard/list` | `length(list)` | The number of items |
| | `map`, `filter`, `fold`, `all` | List functions that take a function |
| | `sum(list)` | The total of a list of numbers |
| | `contains(list, item)` | Whether the item is in the list |
| | `set(list, index, item)` | A list with one item replaced |
| `standard/string` | `length(text)` | The number of bytes |
| | `byteAt(text, at)` | One byte as an `integer` |
| | `slice(text, from, to)` | Part of a string |
| | `join(list, separator)` | One string from many |
| | and the [text functions](#text) below | |
| `standard/number` | `toString(x)` | A number as text |
| | `toNumber(n)` | An `integer` as a `number` |
| | `truncate(x)` | A `number` as an `integer` |
| `standard/single` | `toSingle(x)`, `fromSingle(s)` | Between a `number` and a [`single`](basics.md#single) |
| `standard/map` | `emptyMap()`, `get`, `set`, `remove`, `keys` | Maps. `set` and `remove` give a new map, and `get` gives an `Option`. |
| `standard/json` | `encode(value)`, `decode<T>(text)` | [Writing](basics.md#writing-json) and [reading](basics.md#reading-json) JSON |
| `standard/claim` | `EveryState(start, step, holds)` | A claim about a state machine, for [proofs](proofs.md#claims-about-a-state-machine) |
| `standard/math` | `sqrt`, `sin`, `log` and the like | [Mathematics](#mathematics) on `number` |
| `standard/vector` | `add`, `dot`, `transform` and the like | [Vectors and matrices](#vectors-and-matrices) |
| `standard/crypto` | `sha256`, `hmacSha256` and the like | [Hashing](#hashing) |
| `standard/random` | `Random` | [Secure random numbers](#random-numbers-and-time) |
| `standard/time` | `Clock` | [The time, and waiting](#random-numbers-and-time) |
| `standard/task` | `await`, `awaitAll`, `parallelMap` | [Tasks](concurrency.md) |
| `standard/race` | `race`, `Concurrent` | [Tasks](concurrency.md#race) |

Templates and operators are part of the language and need no import.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import length, map, fold from pure module standard/list;
import slice, join from pure module standard/string;
import toString from pure module standard/number;

main: () => void uses Process
main = () => {
  words = ["to", "be", "or", "not"];
  lengths = map(words, (word) => length(word));
  Process.print(join(words, " ") + "\n");
  Process.print(toString(fold(lengths, 0, (total, n) => total + n)) + "\n");
  Process.print(slice("handler", 0, 4) + "\n");
};
```

```text
to be or not
9
hand
```

## Text

These are in `standard/string`. Positions count bytes, and only the letters a to z have a case.

| Function | What it gives |
| --- | --- |
| `split(text, separator)` | The parts between the separators |
| `find(text, part)` | Where `part` first is, as an `Option<integer>` |
| `replace(text, part, other)` | The text with every `part` changed to `other` |
| `startsWith(text, part)`, `endsWith(text, part)` | Whether it does |
| `trim(text)` | The text without spaces and line ends around it |
| `toLower(text)`, `toUpper(text)` | The text in one case |
| `parseInteger(text)` | An `Option<integer>`: `None` if it is not one, or is too large |

```typescript
shell module main exports main;

import Process from shell module standard/system;
import fold from pure module standard/list;
import split, trim, toUpper, parseInteger from pure module standard/string;

main: () => void uses Process
main = () => Process.print(`${toUpper("total")}: ${total("3, 4, five, 5")}\n`);

total: (string) => integer
total = (line) => fold(split(line, ","), 0, add);

add: (integer, string) => integer
add = (sum, part) => match parseInteger(trim(part)) {
  Some(n) then sum + n
  None then sum
};
```

```text
TOTAL: 12
```

## Mathematics

These are in `standard/math`, which calls the [C library](native.md).

| Functions | On |
| --- | --- |
| `pi`, `sqrt`, `cbrt`, `pow(x, y)`, `hypot(x, y)`, `exp`, `log`, `log2`, `log10` | `number` |
| `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2(y, x)` | `number`, angles in radians |
| `floor`, `ceil`, `round`, `trunc`, `abs`, `min`, `max`, `remainder(x, y)` | `number`. `remainder` takes the sign of `x`. |
| `absInteger`, `minInteger`, `maxInteger` | `integer` |

As in C, a question with no answer, such as `sqrt(-1.0)`, gives a number that is not equal to itself. The last digit of an answer can differ between systems.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;
import pi, hypot, floor from pure module standard/math;

main: () => void uses Process
main = () => {
  Process.print(toString(hypot(3.0, 4.0)) + "\n");
  Process.print(toString(floor(pi * 1000.0)) + "\n");
};
```

```text
5
3141
```

## Vectors and matrices

These are in `standard/vector`, for work in space. `Vec3`, `Vec4` and `Mat4` are records of [`single`](basics.md#single)s, so a program can also write them out and read their fields. A `Mat4` holds its four columns as `x`, `y`, `z` and `w`. Import the types you name.

| Functions | What they give |
| --- | --- |
| `vec3(x, y, z)`, `add`, `subtract`, `scale(v, by)`, `cross`, `normalize` | `Vec3`. `normalize` gives the vector of length 1 that points the same way; for the zero vector its fields are not numbers. |
| `dot`, `magnitude` | `single` |
| `vec4(x, y, z, w)`, `add4`, `subtract4`, `scale4` | `Vec4` |
| `dot4` | `single` |
| `matrix(x, y, z, w)`, `identity`, `combine(first, second)` | `Mat4`. `matrix` takes columns, and `combine` does `second` and then `first`. |
| `transform(m, v)` | The `Vec4` that is `m` times `v` |

A `Vec3` takes 16 bytes and a `Mat4` 64. The fields `x` and `y` share 8 bytes, as do `z` and `w`.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import Vec3, vec3, add, scale, dot from pure module standard/vector;

main: () => void uses Process
main = () => {
  at = after(vec3(0.0, 10.0, 0.0), vec3(3.0, 0.0, 4.0), 0.5);
  Process.print(`${dot(at, at)}\n`);
};

after: (Vec3, Vec3, single) => Vec3
after = (at, speed, seconds) => add(at, scale(speed, seconds));
```

```text
106.25
```

## Lists of records

A list of records of numbers and booleans can be flat: the records side by side, with no object for each. A flat list behaves as any other and is faster to go through. A list written as `[...]`, such as one built by `[...done, record]`, can be flat, and so can the one `map` makes. `set(list, i, { ... })` with the record written out writes into a flat list without making an object. `./trellis --lists <folder>` says for each such `map` whether its list is flat, and if not, what stops it:

```
main:10 map to { at, speed }: flat
main:21 map to { at, speed }: not flat: main:30 reads an item by position
```

A list is flat where the function of the `map` has no effects, reads only fields of the item and gives a record of numbers and booleans, and no item of a list of such records is read whole by position or given to a function that takes any type. Giving a name to an item, as in `p = list[i]`, does not count as reading it whole where only fields of `p` are read after it, in a function with no `try`. Reading one inside a function value or a `spawn` does count. Passing `p` to a small function that only reads its fields is still reading its fields. Records are told apart there by the names of their fields.

An appended list is also not flat where a pattern, such as `[first, ...rest]`, takes an item of a list of such records, or where the record type names a type parameter.

## Hashing

These are in `standard/crypto`. Each takes strings, and the digests are 64 characters of hexadecimal. They are pure.

| Function | What it is for |
| --- | --- |
| `sha256(text)` | A fingerprint of some data |
| `hmacSha256(key, message)` | A code only those with the key can make, to sign a cookie or a request |
| `pbkdf2Sha256(password, salt, rounds)` | What to store for a password. Give each its own salt from `Random.hex`, and hundreds of thousands of rounds. |
| `constantTimeEquals(left, right)` | Compare secrets without the time taken giving them away |

There is no encryption or public keys yet.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import sha256 from pure module standard/crypto;

main: () => void uses Process
main = () => {
  Process.print(sha256("abc") + "\n");
};
```

```text
ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
```

## Random numbers and time

These reach outside the program, so they are effects that show in `uses`, and a test can handle them.

| Operation | What it does |
| --- | --- |
| `Random.between(low, high)` | A secure random `integer`, at least `low` and below `high` |
| `Random.hex(count)` | `count` secure random bytes, as hexadecimal |
| `Clock.now()` | Milliseconds since 1 January 1970, UTC |
| `Clock.ticks()` | Microseconds on a clock that only goes forward, for timing |
| `Clock.sleep(milliseconds)` | Waits. Not yet in WebAssembly. |

A `sleep` in a [task](concurrency.md) is performed by whoever awaits it, so tasks do not wait at the same time.

```typescript
shell module main exports main;

import Process from shell module standard/system;
import Random from shell module standard/random;
import toString from pure module standard/number;

main: () => void uses {Process, Random}
main = () => { loaded(); };

// a test chooses what comes up
loaded: () => void uses Process
loaded = () => {
  try {
    Process.print(toString(roll()) + "\n");
  } handle {
    on Random.between do (low, high) => resume(high - 1);
    on Random.hex do (count) => resume("");
  }
};

roll: () => integer uses Random
roll = () => Random.between(1, 7);
```

```text
6
```

## The standard/system module

`import Files, Process from shell module standard/system;` in a `shell` module.

| Operation | What it does |
| --- | --- |
| `Files.read(path)` | The contents of a file, or `None` |
| `Files.write(path, text)` | Writes a file and says whether it worked |
| `Process.arguments()` | The command line arguments |
| `Process.print(text)` | Writes to standard output |
| `Process.exit(status)` | Ends the program |
