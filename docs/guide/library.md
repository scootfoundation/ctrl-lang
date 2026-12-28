# Standard modules

No function is available without an import. The ones that come with ctrl are in modules whose names start `standard/`, and your own modules cannot use such a name. Those in `standard/task` are on the [Tasks](concurrency.html) page. All are `pure` except `standard/system`, `standard/browser` and `standard/race`, which are `shell`. Types such as `List`, `Map` and `Option`, and their cases, need no import.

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
| `standard/map` | `emptyMap()`, `get`, `set`, `remove`, `keys` | Maps. `set` and `remove` give a new map, and `get` gives an `Option`. |
| `standard/json` | `encode(value)`, `decode<T>(text)` | [Writing](basics.md#writing-json) and [reading](basics.md#reading-json) JSON |
| `standard/task` | `await`, `awaitAll`, `parallelMap` | [Tasks](concurrency.md) |
| `standard/race` | `race`, `Concurrent` | [Tasks](concurrency.md#race) |

Templates and operators are part of the language and need no import.

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { length, map, fold } from pure module standard/list;
import { slice, join } from pure module standard/string;
import { toString } from pure module standard/number;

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
shell module main exports { main };

import { Process } from shell module standard/system;
import { fold } from pure module standard/list;
import { split, trim, toUpper, parseInteger } from pure module standard/string;

total: (string) => integer
total = (line) => fold(split(line, ","), 0, add);

add: (integer, string) => integer
add = (sum, part) => match parseInteger(trim(part)) {
  Some(n) then sum + n
  None then sum
};

main: () => void uses Process
main = () => Process.print(`${toUpper("total")}: ${total("3, 4, five, 5")}\n`);
```

```text
TOTAL: 12
```

## The standard/system module

`import { Files, Process } from shell module standard/system;` in a `shell` module.

| Operation | What it does |
| --- | --- |
| `Files.read(path)` | The contents of a file, or `None` |
| `Files.write(path, text)` | Writes a file and says whether it worked |
| `Process.arguments()` | The command line arguments |
| `Process.print(text)` | Writes to standard output |
| `Process.exit(status)` | Ends the program |
