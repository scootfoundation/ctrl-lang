# The core form

The compiler is moving to a form of its own between the checked program and LLVM IR. Today `lower` goes from the checked tree straight to text, and decides layout, reference counting and calls while it writes. The optimisations rewrite the checked tree, which has some 30 kinds of expression.

`compiler/core.trl` is the form. A block is a list of steps and an end. A step binds a name to one operation on names and literals, or branches. So the order things happen in is the order they are written in, and a call in tail position is marked as one.

## What it covers

A function is built from the core form where `corebuild` can write it, and from the checked tree otherwise, so the two can call each other. Now that is a function with no type parameters and no handlers, over `integer`, `number`, `boolean` and `void`, using names that are not `mutable`, operators, `if`, `return` as the last statement, constants and calls by name. For such a function the IR is the same, byte for byte, either way.

## Stages

1. The plain core, above.
2. Objects, with every copy and release a step of the form. Then records, unions, lists, `match`, function values, effects and `try`, until `lower` reads only the core form. Finding the last read of a name moves from patching the text to a pass over the form.
3. `inline`, `split`, `specialize`, `unpack`, `reuse` and `items` become passes over the core form.
4. A list of records of numbers and booleans is always flat, decided by its type. Reading a whole item of one then makes a copy, which some programs will pay for more often than now.
5. The form gets a meaning in Lean, and is type checked after each pass, counting releases included.
