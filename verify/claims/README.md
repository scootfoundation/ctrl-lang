# Claims still to be proved

What it would mean for a compiler module to be right, as claims (see `docs/guide/proofs.md`). A claim is written and tried here before anyone proves it. `verify/examples/` has the ones with proofs.

    python3 tools/check_claims.py                      # each claim holds on samples and catches a fault
    python3 tools/verify.py verify/claims/specialize   # which are proved

The first needs no Lean. `verify.py` says `not proved` for each claim without a proof in the folder's `Proofs.lean`, so its output is the count of what is left.

`specialize` and `reuse` were picked first: both rewrite the checked program, so a fault gives a wrong value and no error, and neither had a claim.

## Count

| Module | Proved | Open | Run on every input | Cannot be written yet |
| --- | --- | --- | --- | --- |
| `specialize.trl` | 0 | 5 | 3 | 4 |
| `reuse.trl` | 0 | 8 | 1 | 5 |

"Run on every input": the claim has only finitely many different cases, and `main.trl` runs them all, so a proof would add nothing. They are `wantedOnlyForPurePlainMaps`, `readingAsValueIsRefused`, `passingOnIsFollowed` (up to 8 functions) and `wholeReadsAreSeen`. That holds of the compiled claim, run by `check_claims.py`, not of Lean's translation of it.

This counts claims, not how much of a module they cover. The claims about what each module is for, that the program does the same afterwards, are all in the last column, so a high share proved would not mean the module is right.

## Proving one

Take one claim. Add its proof to the folder's `Proofs.lean` under the name `Proof.«claims».«name».holds`; `verify.py --build <folder>` writes `Model.lean`, which gives the statement and the translated functions. `open Trellis.Steps` for the lemmas; `verify/examples/splitting/Proofs.lean` is the pattern to copy. Unfold with `rw [f.eq_def]`, take binds apart with `bind_ok`, and use `decide +kernel` for `text`. "Never false" is enough. When it is proved, change its row and the count here.

The claim and the compiler module are not to be changed to make a proof go through. A claim that turns out false is a finding: raise an issue.

Easiest first:

| Claim | What it says | How the proof goes |
| --- | --- | --- |
| reuse `onlyThatNameIsHidden` | `notReturned` changes a read of that name and no other | cases on `name == found`; no recursion |
| specialize `copyLeavesOtherCalls` | in a copy, a call of another function value is left | unfold `redirect` once |
| reuse `otherExpressionsAreLeft` | `calling` changes only the function's calls of itself | unfold `calling` once for each of the two expressions |
| specialize `removesThatItem` | `without` gives the other items, in order | induction on the index with `Steps.upto`; PR 217 proves the length already |
| reuse `newNamesDiffer` | two records written over bind different names | unfold `over` twice; needs that the text of `n+1` and `n+2` differ |
| reuse `everyFieldIsReadBack` | every field is read from the bound call, at its own place | induction over `read`'s index, then over `sameFields`'s |
| specialize `copyCallsGivenFunction` | a call of the gone parameter calls the given function, with the same arguments | induction over the list for `walkAll` and `strings` |
| reuse `onlyPlainRecordsAreWritten` | only records of at most 16 numbers and booleans are written over | induction over `scalars`'s index |
| reuse `nestedFieldsAreCounted` | fields of records inside count too | the same, one level deeper |
| reuse `onlyBuiltRecordsAreRewritten` | an argument changes only where its parameter has a record and it builds one | induction over `arguments`'s index, with `get_set_self` and `get_set_other` |
| specialize `firstKnownArgumentIsTaken` | the first argument that is the parameter is chosen | induction over `findKnown`'s index, with `onlyCalls` of each parameter of `m` |
| specialize `copyDropsOneParameter` | a copy has one parameter and one type fewer, and the original stays | `removesThatItem` first, then map lemmas |
| reuse `captureIsSeen` | a function in the body that reads the record counts against it | unfold the walk on two fixed bodies |

## What the claims miss

Passing all of these does not make either module right. A fault can get past them: each was tried against a few, and a first round of claims let eight through that a review then found.

- `redirect` is claimed for a call of a function value only. Nothing says what a call that names a function becomes: which copy it goes to, what it passes, or that the copy is asked for.
- `withCopy` is claimed for the names and types of the parameters. Nothing says the copy's body is right, or what else it adds to the program.
- `specialize` as a whole, `copies` and `any` have no claim.
- `arguments` is claimed on calls given as arguments, and `over` on records of fields of one type.
- `reuse` as a whole, `recordsOf`, `ownOf`, `inBody` and `builds` of other shapes of body have no claim.
- The claims that look for a read try one level of nesting.

## Cannot be written yet

| Module | What we want to say | What is missing |
| --- | --- | --- |
| `specialize` | the program does the same afterwards | nothing says what a typed program does: no evaluator of expressions and statements |
| `specialize` | the program is still well typed | no typing relation for the typed tree |
| `specialize` | every call left names a function that has as many parameters as it is given | a predicate for a well-formed `Program`, to assume of the input |
| `specialize` | two different copies never get the same name | the name is built inside `redirect`; a function of its own would let a claim name it |
| `reuse` | a parameter is written over only where its record is not wanted again (`recordsOf`) | `verify.py` translates `recordsOf`, but Lean refuses it: `inBody` passes a function on to `map` |
| `reuse` | no generic function is rewritten (`ownOf`) | `verify.py`: a `return` in a `match` used as a value cannot be translated |
| `reuse` | writing over the record cannot be seen by the program | it rests on `lower` and on the reference counts in the runtime, which are C |
| `reuse` | each record written over binds a new name | `over` is claimed for numbers that count up; the handler that gives them is inside `reuse`, which cannot be translated |
| `reuse` | the program does the same afterwards | the evaluator above, with records |

Not true as it could be written: in a copy, no read of the parameter that is gone is left. A copied function that passed it twice in one call would keep the second ([issue 220](https://github.com/scootfoundation/ctrl-lang/issues/220)). No library function does, so no program reaches it.

## Shapes that keep coming up

These are where a library or compiler helper would save the most.

| Shape | Claims | What would help |
| --- | --- | --- |
| "reaches every child": something is found wherever it stands in a tree | `wholeReadsAreSeen`, `readingAsValueIsRefused` | one list of the places a value can stand, shared; each folder has its own copy of `readWhole` now. A lemma about `walk` once, not once for each use of it |
| "only this is changed, the rest is as it was" | `copyLeavesOtherCalls`, `otherExpressionsAreLeft`, `onlyThatNameIsHidden`, `onlyBuiltRecordsAreRewritten` | equality on records and unions in claims: each claim writes its own `isLocal`, `isBuild` and so on |
| "the same list, but for one place" | `removesThatItem`, `copyDropsOneParameter`, `everyFieldIsReadBack` | list equality in claims, and lemmas for index loops over two lists |
| "a fresh name" | `newNamesDiffer`, the copies' names | a lemma that the text of different integers differs |
| "the result means the same" | every module's main claim | one evaluator of the typed tree; `verify/examples/inlining` and `fusion` each wrote their own |

A claim also has to make an effect's handler itself, so most of these files are handlers for `Types`. A handler for it that claims could import would remove that.
