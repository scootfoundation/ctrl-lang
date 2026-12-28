# Built-in functions and effects

## Always available

| Function | What it gives |
| --- | --- |
| `length(x)` | The items in a list, or the bytes in a string |
| `byteAt(text, at)` | One byte as an `integer` |
| `slice(text, from, to)` | Part of a string |
| `join(list, separator)` | One string from many |
| `toString(x)` | A number as text |
| `toNumber(n)` | An `integer` as a `number` |
| `truncate(x)` | A `number` as an `integer` |
| `sum(list)` | The total of a list of numbers |
| `contains(list, item)` | Whether the item is in the list |
| `emptyMap()`, `get`, `set`, `remove`, `keys` | Maps. `set` and `remove` give a new map, and `get` gives an `Option`. |
| `map`, `filter`, `fold`, `all` | List functions that take a function |
| `encode(value)` | A value as JSON. See [Writing JSON](basics.md#writing-json). |

```typescript
shell module main exports { main };

import { Process } from module system;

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

These need no import either. Positions count bytes, and only the letters a to z have a case.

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

import { Process } from module system;

total: (string) => integer
total = (line) => {
  mutable sum = 0;
  for (part in split(line, ",")) {
    match parseInteger(trim(part)) {
      Some(n) then { sum = sum + n; }
      None then {}
    };
  }
  return sum;
};

main: () => void uses Process
main = () => Process.print(`${toUpper("total")}: ${total("3, 4, five, 5")}\n`);
```

```text
TOTAL: 12
```

## The system module

`import { Files, Process } from module system;` in a `shell` module.

| Operation | What it does |
| --- | --- |
| `Files.read(path)` | The contents of a file, or `None` |
| `Files.write(path, text)` | Writes a file and says whether it worked |
| `Process.arguments()` | The command line arguments |
| `Process.print(text)` | Writes to standard output |
| `Process.exit(status)` | Ends the program |
