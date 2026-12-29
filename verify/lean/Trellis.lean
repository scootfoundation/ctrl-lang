/-
What a translated Trellis program is written over. Each function here has to do
what the compiled program does.

Not modelled: running out of stack or of memory.
-/

namespace Trellis

/-- Why a program stopped. -/
inductive Stop where
  | overflow
  | divisionByZero
  | badIndex
deriving Repr, DecidableEq

/--
A computation that gives a value, `some (.ok v)`, or stops, `some (.error why)`,
or never ends, `none`. A recursive function is defined by `partial_fixpoint`,
so it need not be shown to end before anything is said about it.
-/
abbrev M := ExceptT Stop Option

def smallest : Int := -9223372036854775808
def largest : Int := 9223372036854775807

/-- An `integer` has 64 bits: a result that does not fit stops the program. -/
def checked (n : Int) : M Int :=
  if smallest ≤ n ∧ n ≤ largest then pure n else throw .overflow

def add (a b : Int) : M Int := checked (a + b)
def sub (a b : Int) : M Int := checked (a - b)
def mul (a b : Int) : M Int := checked (a * b)
def neg (a : Int) : M Int := checked (-a)

/-- Division rounds towards zero. -/
def div (a b : Int) : M Int :=
  if b = 0 then throw .divisionByZero else checked (a.tdiv b)

def mod (a b : Int) : M Int :=
  if b = 0 then throw .divisionByZero else pure (a.tmod b)

def length {α : Type} (list : List α) : Int := Int.ofNat list.length

def index {α : Type} (list : List α) (at' : Int) : M α :=
  if at' < 0 then throw .badIndex else
  match list[at'.toNat]? with
  | some value => pure value
  | none => throw .badIndex

def set {α : Type} (list : List α) (at' : Int) (value : α) : M (List α) :=
  if 0 ≤ at' ∧ at' < length list then pure (list.set at'.toNat value) else throw .badIndex

def sum (list : List Int) : M Int := list.foldlM add 0

-- These are abbreviations so that a function that recurses through one can be defined.

abbrev map {α β : Type} (list : List α) (f : α → M β) : M (List β) := list.mapM f

abbrev filter {α : Type} (list : List α) (keep : α → M Bool) : M (List α) := list.filterM keep

abbrev fold {α β : Type} (list : List α) (start : β) (f : β → α → M β) : M β := list.foldlM f start

/-- Stops at the first value that fails the test. -/
abbrev all {α : Type} (list : List α) (test : α → M Bool) : M Bool := list.allM test

/-! For proofs: what it takes for one step and then another to give a value. -/

theorem bind_ok {α β : Type} (x : M α) (f : α → M β) (b : β) :
    (x >>= f) = some (.ok b) ↔ ∃ a, x = some (.ok a) ∧ f a = some (.ok b) := by
  show Option.bind x (ExceptT.bindCont f) = _ ↔ _
  cases x with
  | none => exact ⟨nofun, nofun⟩
  | some r =>
    cases r with
    | error why => exact ⟨nofun, nofun⟩
    | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, same, h⟩ => by cases same; exact h⟩

theorem pure_ok {α : Type} (a b : α) : (pure a : M α) = some (.ok b) ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩

theorem checked_eq_ok (n v : Int) :
    checked n = some (.ok v) ↔ (smallest ≤ n ∧ n ≤ largest) ∧ n = v := by
  unfold checked
  split
  · rw [pure_ok]; simp [*]
  · exact ⟨nofun, fun h => absurd h.1 ‹_›⟩

end Trellis
