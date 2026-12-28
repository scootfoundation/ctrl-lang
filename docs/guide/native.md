# Native code

A program can call C. An `external effect` names the functions, and the `.c` files beside `main.trl` define them. `./trellis` compiles and links them with the program.

## Calling C

```typescript
trusted shell module libc exports { Math };

// each operation is the C function of the same name
external effect Math {
  query sqrt: (number) => number;
  query cubed: (integer) => integer;
}
```

```typescript
trusted pure module geometry exports { hypotenuse };

import { Math } from shell module libc;

// says nothing about `Math`, so `sqrt` goes to C
hypotenuse: (number, number) => number
hypotenuse = (a, b) => Math.sqrt(a * a + b * b);
```

```c
#include <stdint.h>

// sqrt comes with the C library, so only cubed is written here
int64_t cubed(int64_t n) { return n * n * n; }
```

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { toString } from pure module standard/number;
import { hypotenuse } from pure module geometry;
import { Math } from shell module libc;

main: () => void uses {Process, Math}
main = () => {
  Process.print(toString(hypotenuse(3.0, 4.0)) + "\n");
  Process.print(toString(Math.cubed(3)) + "\n");
};
```

```text
5
27
```

A C effect is an effect like any other. A function that calls it says so with `uses`, a test can handle it, and if nothing does, the call goes to C.

## Trusted modules

A module whose first line starts with `trusted` is one whose author vouches for it. The compiler cannot check C, so only a trusted module may:

| It may | Which means |
| --- | --- |
| Declare an `external effect` | The types and kinds written there are believed |
| Call C without saying `uses` | The effect does not reach its callers. `hypotenuse` above is pure. |
| Use `Pointer<T>` | It can hold what C allocates |
| Import from any module | A `trusted pure` module can wrap a `shell` one |

When a function in a trusted module does list the effect in its `uses`, its caller decides what the calls do, so a test can stand in for C. Searching a program for `trusted` finds everything that has to be taken on trust.

## What can cross

| In Trellis | In C | |
| --- | --- | --- |
| `integer` | `int64_t` | |
| `number` | `double` | |
| `boolean` | `bool` | |
| `string` | `const char *` | UTF-8 ending in a zero byte, so C sees it up to the first zero |
| `Pointer<T>` | `void *` or any pointer | `T` is only a name, to keep pointers apart |
| `Option<string>`, `Option<Pointer<T>>` | a pointer that may be `NULL` | Results only |
| `void` | `void` | Results only |

The C signature has to match these exactly. A C library function which takes or returns an `int`, say, needs a small function of your own around it.

- A string given to C is only lent for the call. Copy it to keep it.
- A string C returns is copied, and what C returned is not freed.
- A plain `string` or `Pointer<T>` result that is `NULL` stops the program.
- An operation is `query`, `mutation` or `final`. A `final` one is a C function that does not return, such as one that calls `exit`. C cannot pause.
- The operation's name is the C function's name, so each can be declared once in a program. Names cannot contain `_`.

## Pointers

A `Pointer` stays inside trusted modules. Ordinary code cannot write the type, or import anything that would hand it one, so a trusted module wraps it in a type of its own and does not export that type's case.

```typescript
trusted shell module files exports { File, open, firstLine, close };

external effect Stdio {
  mutation openFile: (string) => Option<Pointer<Stream>>;
  mutation readLine: (Pointer<Stream>) => Option<string>;
  mutation closeFile: (Pointer<Stream>) => void;
}

type Stream = Stream;
type File = Handle(Pointer<Stream>);

open: (string) => Option<File>
open = (path) => match Stdio.openFile(path) {
  Some(stream) then Some(Handle(stream))
  None then None
};

firstLine: (File) => Option<string>
firstLine = (file) => match file {
  Handle(stream) then Stdio.readLine(stream)
};

close: (File) => void
close = (file) => match file {
  Handle(stream) then Stdio.closeFile(stream)
};
```

```c
#include <stdio.h>
#include <string.h>

void *openFile(const char *path) { return fopen(path, "r"); }

const char *readLine(void *file) {
    static char line[1024];
    if (!fgets(line, sizeof line, file)) return NULL;
    line[strcspn(line, "\n")] = 0;
    return line;
}

void closeFile(void *file) { fclose(file); }
```

```typescript
shell module main exports { main };

import { Process } from shell module standard/system;
import { File, open, firstLine, close } from shell module files;

main: () => void uses Process
main = () => {
  match open("no-such-file.txt") {
    None then Process.print("no file\n")
    Some(file) then show(file)
  };
};

show: (File) => void uses Process
show = (file) => {
  match firstLine(file) {
    Some(line) then Process.print(line + "\n")
    None then {}
  };
  close(file);
};
```

```text
no file
```

Nothing frees what a `Pointer` points at. The program calls a C function that does, and must not use the pointer afterwards.

## Libraries

Put what else clang needs in `native.flags` beside `main.trl`, such as `-lsqlite3`. Building a program runs its C through your compiler with those flags, so only build code you would run.

## Tasks

A call left unsaid runs on the thread of the [task](concurrency.md) that makes it, so the C must be safe to call from several threads at once. A call that a function says `uses` is performed by whoever awaits the task, as any effect is, and so is never made by two tasks at once.

A web page cannot have native code.
