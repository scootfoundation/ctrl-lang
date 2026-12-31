# The compiler

A compiler from the [subset](grammar.md) to LLVM IR, written in Trellis.

```
./trellis <folder holding main.trl> <program>     # needs only clang
python3 tools/run_tests.py                      # every program under tests/features/
```

| Module in `compiler/` | What it does |
| --- | --- |
| `lexer`, `parser`, `syntax` | Source text to a syntax tree. `verify/examples/lexer` proves that the lexer never stops part way |
| `load` | Finds the modules of a program, in its folder and the libraries it names, and orders them. `verify/examples/loading` proves that every module comes after those it imports, and once |
| `world` | Module-level names, types and effects |
| `roles` | What `pure`, `state` and `shell` modules may import and export. `verify/examples/roles` proves what it lets a module import, and that a pure or state module's exported values name no effect |
| `shapes` | What a type is |
| `util` | Small helpers, sets of names among them. `verify/examples/sets` proves things of those |
| `layout` | How a value of a type is held. `verify/examples/layout` proves things of it |
| `types`, `check`, `exhaust` | Types, effects and coverage of `match`, giving a `typed` tree. `verify/examples/unify` proves that `unify` is sound, `verify/examples/substituting` that `substitute` fills in each type parameter and changes nothing else, `verify/examples/effects` that `absorb` loses no effect, `verify/examples/answering` that a clause body the checker takes to always answer calls or keeps `resume` on every path, and `verify/examples/coverage` proves things of `exhaust` |
| `held` | A clause's body as the check for calling or storing `resume` reads it, so that binding it to a local counts only where the local is read |
| `linear` | That a `once` value is used at most once, on the typed tree. A generic function is walked again for type parameters filled with `once` values. `verify/examples/once` proves that in an accepted body no run reads one twice, as far as it covers statements, expressions, and the bodies of function values and clauses |
| `inline` | Copies the bodies of small functions that call nothing into their callers, and does not build a record that such a body only reads fields of. Before that, makes one pass of a `map`, `filter`, `fold` or `sum` over what a `map` or `filter` gives, when the functions passed are pure. `verify/examples/fusion` proves that the one pass keeps the value. `verify/examples/lifting` proves that working the conversions of a call's arguments out first keeps their values |
| `copy` | What `inline` puts where it copies a body: the arguments bound to names of the copy, and the body with those names. `verify/examples/inlining` proves things of it |
| `split` | Gives a function that calls itself in tail position a loop of its own, which takes a record as its fields, so that no turn of it builds the record. A record is passed this way when nothing needs it whole except what the function gives back. In every function, a record that a statement writes out and names is bound as its fields in the same way, so a value used on the way to a result is not built. `verify/examples/splitting` proves that binding a written record as its fields keeps their values, and that a body of such statements, rewritten, returns what it did, and `verify/examples/looping` that a turn of such a loop passes on what its arguments held, and `verify/examples/aliasing` that another name for a record held in fields reads those fields |
| `specialize` | Makes the copies of `map`, `spreadMap` and `fold` that call a function written by name directly, and of the functions a list is passed through on the way. `verify/examples/without` proves that the `without` that takes out the item a copy is made for keeps the length of the list, less that item, as far as the claim reaches: not which item it takes out |
| `unpack` | Makes a function that only reads the fields of a record take those fields, so that a record laid out in another is not copied to be passed. `verify/examples/unpacking` proves that reading the fields in their place keeps the value, and `verify/examples/redirecting` that a call of the new function passes the right values |
| `reuse` | Where a function that calls itself in tail position makes a new record of numbers for the next turn, and reads only fields of the one it was given, writes the new one over that one if nothing else holds it |
| `items` | A name given an item of a list, and only read for its fields, has the item's words copied into the frame where the list is flat, so such a read does not keep a list from being flat |
| `core`, `corebuild` | The [core form](core.md) the compiler is moving to, and the functions that are written in it, which so far are those of numbers and booleans |
| `lower` | The typed tree, or the core form of a function that has one, to LLVM IR |
| `lean` | The typed tree to Lean, for [proofs](guide/proofs.md) |

`runtime/trellis_runtime.c` has strings, lists, maps, files and stopping. `library/standard/` has the modules programs import as `standard/…`: the list and text functions written in Trellis, the external effects, and the names of the functions the compiler supplies (`intrinsicsOf` in `world.trl`).

The type variables are an effect, `Types`, with one handler around both checking and code generation, so no pass is needed to write the solved types back into the tree. A number literal such as `1.5` is written into the IR as it is, and LLVM turns it into bits, because Trellis has no operation that gives the bits of a double. A compile error is printed on standard output, because Trellis has no operation for standard error; `./trellis` moves it to standard error.

`verify/claims/` has claims about `specialize` and `reuse` that are not proved yet.

[Where Trellis made this awkward](findings.md).

## Loops LLVM cannot compile

LLVM 18 makes a loop of some calls a function makes of itself that are not in tail position, such as one followed by `return 1`. Where the same function has a `musttail` call, it then puts a step after that call and stops with `failed to perform tail call elimination` ([issue 231](https://github.com/scootfoundation/trellis-lang/issues/231)). `./trellis` then optimizes the IR, finds the functions where a `musttail` call is no longer followed by `ret`, and builds again with those marked so that no loop is made of them. The calls such a function makes of itself that are not `musttail` take stack; loops elsewhere in the program are still made. A program that builds the first time is built as before. Clang's messages and the files of the second build are kept in a temporary directory, so `./trellis` writes only the program and its `.ll` beside it.

## Speed

`python3 tools/bench.py` times the compiler on its own source and runs the programs under `tools/bench/`.

`./trellis` builds programs with clang's `-O2`. A program with less than 1 MB of IR also has the runtime joined to it before it is optimized (`-mlink-bitcode-file`), so that reference counting and list reads are inlined. Larger programs, such as the compiler, have so many of these calls that inlining them makes clang take several times as long, so there the runtime is compiled beside them.

A list is one leaf, with all its items side by side, or a balanced tree whose leaves hold up to 32 of them. Appending, or adding a leaf to the end of one that nothing else holds, keeps a single leaf, so a list built that way is a flat array. The first change to one that something else holds (a write, taking the head off, adding to the front or joining) turns it into a tree without moving it, so that each later change copies one path and not the whole list. A list is also turned into a tree before a task on another thread can reach it, so that no two threads rearrange one. A list that has become a tree stays one. A leaf notes where its items start, so that taking the head off need not move them. `map`, `filter` and `fold` take a list a leaf at a time, with `leafAt`, which `standard/list` does not export, and `map` and `filter` append what they make from each leaf in one go. A tree is then searched once for each leaf and not once for each item.

Whether each type parameter stands for effects, and which unions can hold a `once` value, are worked out once for a module or program. Working them out again at each use took time that grew exponentially with types that refer to each other.

## Memory

Memory is reference counted. Every object has a 16-byte header: the number of holders, its size, its kind and which of its words are objects. The compiler adds the calls that take and release references, following one rule: every name in scope and every result is an owner.

- Reading a name takes a new reference, except at the last read, which hands over the one the name holds. Passing a value on hands the reference over, so a called function owns its arguments, its handlers and its own function value.
- The built-in operations borrow what they are given, except that `set`, `[...list, x]` and `+` on strings take over their first operand.
- What a function still owns is released before it returns, before a tail call, and on the way out past a `final` operation. A value that is never handed over is therefore released when its scope ends, not straight after its last use.
- A generic function is built once for each layout of its type parameters (`layout.trl`), so the compiler always knows which values are counted. A layout is a plain word (a number or boolean), an object, or a record of at most 16 words, those of the records in it included, with which of them are objects. A wider record counts as any other object, so there are only so many layouts and a generic function that calls itself with an ever larger type is still built a fixed number of times. An operation with type parameters has its clause built only for objects and plain words so far.
- Freed objects of up to 512 bytes are reused for new ones.

A reference cycle is never freed. Only a `mutable` that a handler clause shares could form one, by holding a function that leads back to it. `TRELLIS_CHECK_MEMORY` reports what was left.

Run a program with `TRELLIS_CHECK_MEMORY=1` to have it report how many objects were left when it ended. Compile the runtime with `-DTRELLIS_CHECK_RELEASED` to stop the program if a released object is touched. `tools/run_tests.py` does both.

### Last reads and updates in place

A name that holds an object keeps its reference in a stack slot. Every read is first written as a placeholder. When the whole function has been built, `moving` in `lower.trl` works out from its jumps which slots are read again. A read with a later one takes a new reference, and the last read empties the slot, so that the release at the end of the scope finds nothing.

Reading a field of a record that a name holds takes no reference to the record. The word is read where it is, and the record is let go there only if that was the last read of it.

A map is a balanced tree ordered by key, so that `keys` gives them in order. One that its only holder builds up from empty is a hash table until something needs the tree: listing or removing keys, adding to it while something else holds it, another thread reaching it, or keys that collide too much. It is then turned into the tree without being moved, and stays one.

The runtime's `_owned` functions and `trellis_string_append` change a part of a list, map or string where it is when its count is one, and copy it otherwise. Which of the two happens cannot be told from inside Trellis. A list built by appending, or a map updated in a loop, is then changed in place. A mutable that a handler shares gives its reference up for `name = set(name, ...)` and `name = [...name, x]`, where nothing else in the expression could read it.

`{ ...record, field: value }` changes the record where it is when nothing else holds it (`trellis_unshared`). Where the value is `record.field + more`, `more` is added to the string after that, when the field is its only holder, so that building a string in a record does not copy it at every step. A record written without a spread reads such a field of a name that is not `mutable` after all its other values, so that the record read from has been let go and the string has one holder. An arm of a `match` that takes the fields of a case releases the subject once they are bound, not at the end of the match. If nothing else held it, the fields are then held by their names alone, and a case or record of the same size built in the arm takes its memory (`trellis_reuse`).

For `[first, ...rest]` the arm takes the subject over once `first` is bound, and `rest` is the same list with its start moved on if nothing else held it (`trellis_list_tail_owned`).

### Records within records

A field that is a record of at most 16 words is laid out in the record that holds it, so the two are one object. A path such as `a.b.c` reads the word where it is. Reading `a.b` whole makes a copy, which a program cannot tell from the original, since records have no identity.

Counting a reference to what threads share is atomic, and many threads counting one object pass it from core to core, so reading does not count where it need not. `length` and a read by position look at a list named by a local where it is (`seen`), a number or boolean field of an item is read without taking the item (`trellis_list_word`), and the arguments of a call that are only names no `mutable` declares are read after the others, so that a list passed on and also read is handed over at its last use (`namesLast`, `aliasesLast`).

`inline` reads the fields of a small function's argument through the path or name it was given (`p.at.x`), and `unpack` passes a function that only reads a record's fields those fields, so neither makes a copy. An argument that makes one kind of number from another (`toSingle(dt)`) is bound before the copy (`lift`), since among the copy's bindings it would count as a call, which could assign to a local, and the path would be read into a record. A record that is kept whole, in a list that is not flat or a union case, is still copied out of the record that held it. A constant record passed where its fields are taken is given a name first, so it is read like a local one.

A record a call returns is not made where it holds only numbers and booleans and the function that binds its name only ever reads a field of it: `lower` gives the call room in its own frame, and calls a copy of the function that writes the words there (`intoStack`, `intoCopy`). The words stand behind the header of a constant, so that counting references does nothing to them. That is only for a function whose every result, a `return` in an arm of a `match` among them, is a record written out, since one that is what another call returns would no longer be a tail call, and only in a function with no `try`, whose clauses could keep a name. A call written straight into another record, such as `{ x: f(a), y: f(b) }`, is given room the same way, and its words are copied into that record.

A top-level constant that isn't written out as a number, text or boolean is a function that works the value out on its first call and keeps it (`keptConstant` in `lower.trl`, `trellis_constant`). What it keeps, and everything that reaches, is never counted or released, so tasks can read it freely. In a program with tasks its long lists and its maps are first turned into trees, since a list or map that a task can reach is never changed in place.

### `single`

A `single` is held in its word as the `number` equal to it, so reading, comparing and passing one are those of a `number`. Arithmetic on two is done in 64 bits and then rounded, which gives the same result as 32-bit arithmetic for one operation, and LLVM does it in 32 bits where it can.

In a record, two `single`s next to each other share a word as two 32-bit floats, the first in the low half. A lone one is in the low half of its own word. Reading a field widens it, and writing one narrows it (`layout.trl` says where each is).

### Flat lists

A list of records of numbers and booleans can keep them side by side in its leaves, with no object for each. Only `map` makes one: where its function is written by name, only reads the words of the record it is given (so `unpack` has taken it apart) and gives such a record, the loop hands the words over from where the item is, and the function writes its result straight into the new list (`flatMapOf` in `lower.trl`, `trellis_list_flat_map`). A `fold` over such records reads them in place in the same way. `specialize` makes the copies of `map`, `spreadMap` and `fold` that call the function directly.

`map` with a function written where it is makes a flat list too, where that function has no effects, only reads fields of the item and gives a record of numbers and booleans, whatever names it uses from around it (`lambdaMap`, `trellis_list_flat_map_with`). A `fold` with such a function, adding into a number or a boolean, reads the items where they are too (`lambdaFold`, `trellis_list_flat_fold_with`). The total may also be a record of numbers and booleans, of at most 8 words, that the function only reads fields of: the loop holds it behind the header of a constant and the function writes each next total over it, having read all it reads of the last one first (`trellis_list_flat_fold_words`). A flat `map` runs on one thread.

`filter` with a function written where it is that has no effects and only reads fields of the item tests the items where they are (`lambdaFilter`, `trellis_list_flat_filter`), and copies the ones it keeps into a list of the same form as the one it was given, so it does not stop a list being flat either.

Where the function ends by calling another with no effects, that one gets a copy that writes its result into the list, so the call makes no record either (`intoCopy`).

`./trellis --lists <folder>` prints what was decided for each `map` and why (`listReport`).

Reading an item of a flat list whole makes a copy, which a program cannot tell from the original. So that a program does not pay for that again and again, `map` makes a flat list only where no item of a list of such records is read whole by position or given to a generic function (`keptWhole`). A list pattern that takes an item of a flat list copies it, once for each time, which costs less than the maps that made the list flat save. Reading a number or boolean of an item by position (`all[i].at.x`) reads the word where it is, so it does not count. That read, and a pattern, still count against a `map` with a function written where it is that calls something, since that `map` would otherwise run on several threads and a flat one does not. Records are told apart there by the names of their fields.

## Native code

An operation of an external effect outside `standard/` is the C function of its name. `lower.trl` writes a function around each which converts the words Trellis passes to the C types and back, and releases the arguments. A `trusted` module's functions start with the handler of every such effect, so a call that no `uses` or `try` accounts for reaches C. The checker lets exactly those go unsaid.

`standard/math` is written this way, over the C library. `standard/crypto`, `standard/random` and `standard/time` are external effects whose C is in the runtime as `trellis_…` functions, which take and give Trellis's own values, so a string keeps its zero bytes. A trusted module may leave `Crypto` unsaid, as it may a C effect, and not the other two.

`./trellis` compiles the `.c` files on their own, so that the runtime is only joined to the Trellis program.

### WebAssembly

`docs/guide/playground/wasmify.js` turns the IR into what WebAssembly accepts: it has no `tailcc`, so calls in tail position are only marked `tail`. The program is then optimised with `-O2` and `-msimd128`. LLVM's optimiser makes one return out of several, which takes a call out of tail position, so `retail` gives each such call a return of its own again, and the last step generates code without running the passes a second time. The compiler that the playground runs is not optimised this way, because it is large and clang would take too long on it in WebAssembly.

## Building from the seed

`seed/trellisc.ll` is the compiler as LLVM IR. `./trellis` links it with the runtime, uses it to compile `compiler/`, and keeps the result as `build/trellisc`.

The seed may be older than the sources. It only has to be able to compile them, and the runtime has to keep the functions it calls. So a new language feature takes two steps:

1. Teach the compiler the feature without using it in `compiler/`.
2. Run `tools/update_seed.sh`. The compiler may use the feature from then on.

`tools/update_seed.sh` saves a new seed only if the compiler rebuilds itself identically, and `tools/run_tests.py` checks the same.

A first Python compiler built the first seed. It is in the git history, up to [PR 5](https://github.com/scootfoundation/trellis-lang/pull/5). Compiling its own source (about 7,500 lines) took 1.3 seconds and 24 MB of memory on the development machine, which was x86-64 Linux. Before memory was freed it took 0.6 seconds and 584 MB. The seed has not been tried on another system.

## How effects are compiled

A function type's effects come in two kinds, and they are passed differently.

- An effect **written by name**, as in `() => A uses Fail`, is an extra argument. Whoever calls the function passes the handler.
- An effect from a **type parameter**, as in `T => T uses E`, is not passed. The function value captured its handler where it was made.

This is what makes a callback go to the handler around the place it was written, and not to one inside the function that runs it. Where a value of one shape is used as the other, the compiler wraps it.

A handler is a block of one function per operation. A `final` operation runs its clause, sets a flag holding the result, and each caller returns until the `try` that owns the handler takes it. A `query` or `mutation` clause that only ends by calling `resume` is an ordinary call, which costs nothing extra. `verify/examples/resuming` proves that a clause made such a call does nothing with what `resume` gives but return it, and `verify/examples/answering` that a clause calls or keeps `resume` on every path.

### Paused code

A clause pauses the code that asked if it is a `pause` clause, does more work after `resume` returns, or keeps `resume` as a value. A `try` with such a clause runs its block on a stack of its own, 8 MB of which only the pages used take memory. The operation switches back to the code around the `try`, which calls the clause with a function value for `resume`. Calling that value switches in again.

The value holds the paused code. Dropping it unrun unwinds that code the way a `final` operation does, releasing what it holds.

Calling a kept `resume` hands over the caller's handlers. For each effect named in its type, the `try` gives the block and the clauses a stand-in: a block that holds a mark and the handler around the `try`, and is never changed. The value given out for `resume` takes a handler for each of those effects, binds the stand-in to it, and carries on with a tail call. Every operation follows a stand-in to a handler (`trellis_handler`): the innermost binding, itself looked up further out than where it was made, or else the handler the stand-in holds.

Each stack keeps its own list of bindings, so a call that is paused from around takes them with it, and calls that end out of order do not disturb each other. A list is never changed. A call that is not a tail call holds on to the list and puts it back when it returns, which is what ends the bindings made in it. So a scheduler that hands `resume` on from a clause runs in a stack that does not grow. A call by name needs none of this where the callee cannot end in a tail call of something unknown, directly or through others, and neither does performing an operation where no clause that answers on the performer's stack can; the compiler works that out once every function is built (`leaving`). A new binding of a stand-in replaces the one on the same list, so the list does not grow either; what is bound is what the handler means where it is bound, not a way to it through bindings that a later call may replace.

A task is started with what each stand-in it can reach stands for there, and sees only that, whether a thread takes it or it runs where it is awaited. In a program without a kept `resume` none of this is done: the calls that would do it are empty and are optimized away.

## Tasks

`spawn x` is read by the parser as a call to `started` in `library/standard/task.trl`, under the name `spawn$`, which a program cannot write. The rest of the feature is that module, `standard/race`, a few built-in operations on a task, and the runtime.

A `Task` holds the runtime's handle for its task, a counted object. Releasing the last reference cancels the task, so cancellation needs nothing from the compiler beyond what it does for any value. The task itself is allocated apart from the handle, and is freed by whichever of the handle and its thread is done with it last.

A list's large leaf is split into a tree when it is first to be shared between threads, since a change to one splits it in place and no thread may change a shared list. The split leaves a copy of the items side by side, `whole`, which a read by position goes to (`share_split`, `leaf_of`), at 8 bytes more for each word of the list. What `spreadMap` shares out it appends back into one leaf, so that the list it gives is read the same way once shared.

`inline` also turns a `map` whose function has no effects, and calls something, into `spreadMap`, from `standard/spread`, which `load` adds to any program that has `standard/list`. For a list of more than 256 items it times 16, and leaves the list to `map` if they took less than 0.2 µs each. Otherwise it works alone, looking at the clock as it goes, and shares the rest of the list only once that has taken 1 ms and at least 4 ms are left.

The runtime has a thread for each core but one, which take tasks from a queue. A task no thread has taken when it is awaited runs there, as an ordinary call, so `TRELLIS_THREADS=0` and the web need no threads at all.

In a program that imports `standard/task`, each operation in a handler is wrapped. The wrapper compares the task that installed the handler with the one running. If they differ, it makes a function which performs the operation and sends that to whoever awaits the task. Programs without tasks are compiled as before.

A value that crosses to another thread is marked first, with everything it reaches, by making its count negative. Marked objects are counted with atomic operations and never changed in place. The runtime's allocator, paused blocks and unwinding flag are separate for each thread.

Cost on one thread: the extra test in counting and the per-thread flag made the effects benchmark about 25% slower (0.24 s to 0.30 s), and the others at most a few hundredths of a second.

## Limits

- A `query` or `mutation` clause must call `resume` or keep it on every path, but what is kept may still be dropped without being called, which unwinds the paused code.
- A paused block has 8 MB of stack, and going past it stops the program.
- A function value is only adapted at the top. A `List` of pure functions cannot be passed where a list of functions that use `Ask` is wanted.
- A `final` operation performed after its `try` has ended, through a function value that escaped it, stops the program.
- Reading by position takes constant time in a list that is one leaf, and logarithmic time in one that has become a tree.
