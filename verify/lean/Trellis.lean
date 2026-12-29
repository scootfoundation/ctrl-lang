import Lean.Elab.Tactic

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

/-- A `string` is bytes, which need not be UTF-8: `slice` can cut a letter. -/
abbrev Text := List UInt8

def text (written : String) : Text := written.toUTF8.toList

def byteAt (value : Text) (at' : Int) : M Int := do
  pure (Int.ofNat (← index value at').toNat)

def slice (value : Text) (start stop : Int) : M Text :=
  if 0 ≤ start ∧ start ≤ stop ∧ stop ≤ length value then
    pure ((value.drop start.toNat).take (stop - start).toNat)
  else throw .badIndex

def join (parts : List Text) (between : Text) : Text := between.intercalate parts

/-- What `toString` gives for an `integer`. -/
def ofInt (n : Int) : Text := text (toString n)

-- These are abbreviations so that a function that recurses through one can be defined.

abbrev map {m : Type → Type} [Monad m] {α β : Type} (list : List α) (f : α → m β) : m (List β) :=
  list.mapM f

abbrev filter {m : Type → Type} [Monad m] {α : Type} (list : List α) (keep : α → m Bool) : m (List α) :=
  list.filterM keep

abbrev fold {m : Type → Type} [Monad m] {α β : Type} (list : List α) (start : β) (f : β → α → m β) : m β :=
  list.foldlM f start

/-- Stops at the first value that fails the test. -/
abbrev all {m : Type → Type} [Monad m] {α : Type} (list : List α) (test : α → m Bool) : m Bool :=
  list.allM test

/-!
Effects. A computation that performs them runs over the state `σ` that its
handlers keep, and can be left by a `final` operation that carries an `ε`.
A handler is a record of its operations, which each program declares.
-/

/-- Why a computation with handlers ended early. -/
inductive Why (ε : Type) where
  | stop (why : Stop)
  | raised (what : ε)

abbrev E (σ ε : Type) := ExceptT (Why ε) (StateT σ Option)

instance {σ ε : Type} : MonadLift M (E σ ε) where
  monadLift x := ExceptT.mk (fun s => Option.map (fun r => (r.mapError Why.stop, s)) x)

/-- A handler from outside a `try`, as used in its block. -/
def widen {σ ε L A α : Type} (x : E σ ε α) : E (σ × L) (ε ⊕ A) α :=
  ExceptT.mk (fun s => Option.map (fun (r, t) => (r.mapError (fun
    | .stop why => .stop why
    | .raised what => .raised (.inl what)), (t, s.2))) (x.run s.1))

/-- A handler from outside a `try`, as used in its `final` clauses. -/
def beside {σ ε L α : Type} (x : E σ ε α) : E (σ × L) ε α :=
  ExceptT.mk (fun s => Option.map (fun (r, t) => (r, (t, s.2))) (x.run s.1))

/--
A `try`: the block runs with the mutables `init` beside the state, and if a
`final` operation of its own leaves it, the clause for that gives the result.
-/
def handling {σ ε L A α : Type} (init : L) (body : E (σ × L) (ε ⊕ A) α) (final : A → E (σ × L) ε α) :
    E σ ε α :=
  ExceptT.mk (fun s => (body.run (s, init)).bind (fun (r, t) =>
    match r with
    | .ok v => some (.ok v, t.1)
    | .error (.stop why) => some (.error (.stop why), t.1)
    | .error (.raised (.inl what)) => some (.error (.raised what), t.1)
    | .error (.raised (.inr what)) => Option.map (fun (r, u) => (r, u.1)) ((final what).run t)))

/-- A `try` in a function that uses no effects. -/
def run {α : Type} (x : E Unit Empty α) : M α :=
  ExceptT.mk (Option.map (fun (r, _) => r.mapError (fun
    | .stop why => why
    | .raised what => nomatch what)) (x.run ()))

def read {σ L ε α : Type} (get : L → α) : E (σ × L) ε α := do
  pure (get (← getThe (σ × L)).2)

def write {σ L ε : Type} (put : L → L) : E (σ × L) ε Unit :=
  modifyThe (σ × L) (fun s => (s.1, put s.2))

/-- An operation that returns `never`. -/
def stopped {σ ε α : Type} (x : E σ ε Empty) : E σ ε α := do
  nomatch (← x)

/-! So that a function that recurses inside a `try`, or through a handler, can be defined. -/

section
open Lean.Order

theorem option_map_mono {α β : Type} (f : α → β) {x y : Option α} (h : x ⊑ y) :
    Option.map f x ⊑ Option.map f y := by
  cases h with
  | bot => exact FlatOrder.rel.bot
  | refl => exact PartialOrder.rel_refl

@[partial_fixpoint_monotone]
theorem monotone_handling {γ : Sort _} [PartialOrder γ] {σ ε L A α : Type} (init : L)
    (body : γ → E (σ × L) (ε ⊕ A) α) (final : γ → A → E (σ × L) ε α)
    (hb : monotone body) (hf : monotone final) :
    monotone (fun x => handling init (body x) (final x)) := by
  intro x y h s
  refine PartialOrder.rel_trans (MonoBind.bind_mono_left (m := Option) (hb x y h (s, init)))
    (MonoBind.bind_mono_right (m := Option) (fun ⟨r, t⟩ => ?_))
  cases r with
  | ok v => exact PartialOrder.rel_refl
  | error e =>
    cases e with
    | stop why => exact PartialOrder.rel_refl
    | raised what =>
      cases what with
      | inl w => exact PartialOrder.rel_refl
      | inr w => exact option_map_mono _ (hf x y h w t)

@[partial_fixpoint_monotone]
theorem monotone_run {γ : Sort _} [PartialOrder γ] {α : Type} (x : γ → E Unit Empty α) (h : monotone x) :
    monotone (fun g => run (x g)) := fun a b r => option_map_mono _ (h a b r ())

@[partial_fixpoint_monotone]
theorem monotone_lifted {γ : Sort _} [PartialOrder γ] {σ ε α : Type} (x : γ → M α) (h : monotone x) :
    monotone (fun g => (liftM (x g) : E σ ε α)) := fun a b r _ => option_map_mono _ (h a b r)
end

/-!
So that a function generic over effects can stand inside a recursion, what is
written from a program proves that it does no less when given functions that do
no less. These are what those proofs use.
-/

section
open Lean.Order

theorem admissible_below {α : Sort _} {β : α → Sort _} [∀ a, CCPO (β a)] (top : ∀ a, β a) :
    admissible (fun w : ∀ a, β a => ∀ a, w a ⊑ top a) :=
  fun _ hc h => csup_le (α := ∀ a, β a) hc h

theorem admissible_under {α : Sort _} [CCPO α] (top : α) : admissible (fun w : α => w ⊑ top) :=
  fun _ hc h => csup_le hc h

theorem rel_bind {m : Type → Type} [Monad m] [∀ α, PartialOrder (m α)] [MonoBind m] {α β : Type}
    {x y : m α} {f g : α → m β} (h : x ⊑ y) (k : ∀ a, f a ⊑ g a) : (x >>= f) ⊑ (y >>= g) :=
  PartialOrder.rel_trans (MonoBind.bind_mono_left h) (MonoBind.bind_mono_right k)

end

macro "trellis_admissible" : tactic => `(tactic| repeat' (first
  | exact Trellis.admissible_below _
  | exact Trellis.admissible_under _
  | refine Lean.Order.admissible_pi_apply _ (fun _ => ?_)))

section
open Lean Meta Elab Tactic

/--
Induction on functions that call each other and are defined as fixpoints, for a
goal that says of each, in any order, `∀ xs, f xs fixed ⊑ top`. Lean puts the
motives of `fixpoint_induct` in an order of its own, so they are matched by name.
-/
elab "trellis_fixpoint " induct:ident : tactic => withMainContext do
  let start ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo induct)
  -- What Lean holds fixed through the recursion are inputs that come before the
  -- motives. Those the goal still says `∀` of are taken out of it.
  let mut fixed : Array Name := #[]
  let mut ahead ← inferType start
  repeat
    ahead ← whnfR ahead
    let .forallE name domain body info := ahead | break
    if ← forallTelescope domain fun _ result => pure result.isProp then break
    if info.isExplicit then fixed := fixed.push name
    ahead := body
  let here ← getMainGoal >>= fun goal => goal.withContext getLCtx
  if fixed.any (fun name => (here.findFromUserName? name).isNone) then
    let mut goal ← getMainGoal
    let mut inside : Array FVarId := #[]
    while (← instantiateMVars (← goal.getType)).cleanupAnnotations.isForall do
      let (one, next) ← goal.intro1P
      inside := inside.push one
      goal := next
    let others ← goal.withContext do
      inside.filterM fun one => do pure !(fixed.contains (← one.getUserName))
    let (_, reverted) ← goal.revert others (preserveOrder := true)
    replaceMainGoal [reverted]
  withMainContext do
  let goal ← getMainGoal
  let mut claims : Array (Name × Expr) := #[]
  let mut rest ← instantiateMVars (← goal.getType)
  while rest.isAppOfArity ``And 2 do
    let one := rest.appFn!.appArg!
    let name ← forallTelescope one fun _ body => pure body.appFn!.appArg!.getAppFn.constName!
    claims := claims.push (name, one)
    rest := rest.appArg!
  let name ← forallTelescope rest fun _ body => pure body.appFn!.appArg!.getAppFn.constName!
  claims := claims.push (name, rest)
  let given ← fixed.mapM fun name => do
    let some found := (← getLCtx).findFromUserName? name
      | throwError "trellis_fixpoint: nothing is called {name}"
    pure found.toExpr
  let mut type ← inferType start
  -- the implicit inputs and the fixed ones come first
  let mut applied := start
  let mut used := 0
  repeat
    type ← whnfR type
    let .forallE _ domain body info := type | break
    if info.isExplicit then
      if used < given.size then
        unless ← isDefEq domain (← inferType given[used]!) do
          throwError "trellis_fixpoint: what is held fixed has another type here"
        applied := mkApp applied given[used]!
        type := body.instantiate1 given[used]!
        used := used + 1
      else break
    else
      let hole ← mkFreshExprMVar domain
      applied := mkApp applied hole
      type := body.instantiate1 hole
  -- what each motive is of is read off the conclusion
  let owners ← forallTelescope type fun args conclusion => do
    let mut found : Array (Expr × Name) := #[]
    let mut rest := conclusion
    let owner (one : Expr) : MetaM (Expr × Name) := do
      let of ← lambdaTelescope one.appArg! fun _ body => pure body.getAppFn.constName!
      pure (one.appFn!, of)
    while rest.isAppOfArity ``And 2 do
      found := found.push (← owner rest.appFn!.appArg!)
      rest := rest.appArg!
    found := found.push (← owner rest)
    pure (found.map fun (motive, of) => (args.idxOf motive, of))
  for i in [0:claims.size] do
    let .forallE _ domain body _ ← whnfR type | throwError "trellis_fixpoint: too few motives"
    let some (_, of) := owners.find? (·.1 == i) | throwError "trellis_fixpoint: a motive of no function"
    let some (_, claim) := claims.find? (·.1 == of) | throwError "trellis_fixpoint: no claim about {of}"
    let motive ← withLocalDeclD `rec domain.bindingDomain! fun rec => do
      let said ← forallTelescope claim fun xs body => do
        let top := body.appArg!
        mkForallFVars xs (mkApp (mkApp body.appFn!.appFn! (mkAppN rec xs)) top)
      mkLambdaFVars #[rec] said
    applied := mkApp applied motive
    type := body.instantiate1 motive
  let (holes, _, conclusion) ← forallMetaTelescope type
  let proof := mkAppN applied holes
  -- the conclusion is in Lean's order, so the goal is put together from its parts
  let mut parts : Array (Name × Expr) := #[]
  let mut proofRest := proof
  let mut typeRest := conclusion
  let nameOf (one : Expr) : MetaM Name :=
    forallTelescope one.headBeta fun _ body => pure body.appFn!.appArg!.headBeta.getAppFn.constName!
  while typeRest.isAppOfArity ``And 2 do
    parts := parts.push (← nameOf typeRest.appFn!.appArg!, ← mkAppM ``And.left #[proofRest])
    proofRest ← mkAppM ``And.right #[proofRest]
    typeRest := typeRest.appArg!
  parts := parts.push (← nameOf typeRest, proofRest)
  let part (name : Name) : TacticM Expr := do
    let some (_, found) := parts.find? (·.1 == name) | throwError "trellis_fixpoint: nothing about {name}"
    pure found
  let mut whole ← part claims.back!.1
  for (name, _) in claims.pop.reverse do
    whole ← mkAppM ``And.intro #[← part name, whole]
  goal.assign (← instantiateMVars whole)
  let left ← holes.toList.mapM fun hole => do
    hole.mvarId!.change (← Core.betaReduce (← instantiateMVars (← inferType hole)))
  replaceMainGoal left

/--
For a goal that one call does no more than another of the same function, which
is given functions that do no less: what was proved of that function says so.
-/
elab "trellis_call" : tactic => withMainContext do
  let type ← instantiateMVars (← (← getMainGoal).getType)
  let some one := type.consumeMData.getAppArgs.reverse[1]? | throwError "trellis_call: not a comparison"
  let some called := one.getAppFn.constName? | throwError "trellis_call: not a call"
  evalTactic (← `(tactic| apply $(mkIdent (called ++ `rel))))

end

macro "trellis_rel" : tactic => `(tactic| repeat' (first
  | exact Lean.Order.PartialOrder.rel_refl
  | solve_by_elim (maxDepth := 2)
  | refine Trellis.rel_bind ?_ (fun _ => ?_)
  | trellis_call
  | split))

/-!
Maps. The entries are kept in the order of their keys, which `keys` gives them
in: integers by size, strings by their bytes.
-/

structure Map (κ ν : Type) where
  entries : List (κ × ν)

namespace Map
variable {κ ν : Type}

def empty : Map κ ν := ⟨[]⟩

/-- What every map a program makes meets, and what a claim assumes of one it is given. -/
def valid [LT κ] (m : Map κ ν) : Prop := m.entries.Pairwise (fun a b => a.1 < b.1)

def lookup [DecidableEq κ] (key : κ) : List (κ × ν) → Option ν
  | [] => none
  | (k, v) :: rest => if key = k then some v else lookup key rest

def place [DecidableEq κ] [LT κ] [DecidableLT κ] (key : κ) (value : ν) : List (κ × ν) → List (κ × ν)
  | [] => [(key, value)]
  | (k, v) :: rest =>
    if key = k then (key, value) :: rest
    else if key < k then (key, value) :: (k, v) :: rest
    else (k, v) :: place key value rest

def get [DecidableEq κ] (m : Map κ ν) (key : κ) : Option ν := lookup key m.entries

def set [DecidableEq κ] [LT κ] [DecidableLT κ] (m : Map κ ν) (key : κ) (value : ν) : Map κ ν :=
  ⟨place key value m.entries⟩

def remove [DecidableEq κ] (m : Map κ ν) (key : κ) : Map κ ν :=
  ⟨m.entries.filter (fun entry => entry.1 ≠ key)⟩

def keys (m : Map κ ν) : List κ := m.entries.map Prod.fst

/-- So that what a value has to meet can be said of a value held in its own maps. -/
theorem sizeOf_held [SizeOf κ] [SizeOf ν] {m : Map κ ν} {entry : κ × ν} (held : entry ∈ m.entries) :
    sizeOf entry.2 < sizeOf m := by
  have := List.sizeOf_lt_of_mem held
  obtain ⟨_, _⟩ := entry
  obtain ⟨_⟩ := m
  simp at *
  omega

theorem get_empty [DecidableEq κ] (key : κ) : (empty : Map κ ν).get key = none := rfl

theorem get_set_self [DecidableEq κ] [LT κ] [DecidableLT κ] (m : Map κ ν) (key : κ) (value : ν) :
    (m.set key value).get key = some value := by
  show lookup key (place key value m.entries) = some value
  induction m.entries with
  | nil => simp [place, lookup]
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    by_cases same : key = k
    · simp [place, lookup, same]
    · by_cases before : key < k <;> simp [place, lookup, same, before, ih]

theorem get_set_other [DecidableEq κ] [LT κ] [DecidableLT κ] (m : Map κ ν) (key other : κ) (value : ν)
    (differ : other ≠ key) : (m.set key value).get other = m.get other := by
  show lookup other (place key value m.entries) = lookup other m.entries
  induction m.entries with
  | nil => simp [place, lookup, differ]
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    by_cases same : key = k
    · subst same; simp [place, lookup, differ]
    · by_cases before : key < k
      · simp [place, lookup, same, before, differ]
      · simp [place, lookup, same, before, ih]

theorem get_remove_self [DecidableEq κ] (m : Map κ ν) (key : κ) : (m.remove key).get key = none := by
  show lookup key (m.entries.filter _) = none
  induction m.entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    by_cases same : k = key
    · rw [List.filter_cons_of_neg (by simp [same])]; exact ih
    · rw [List.filter_cons_of_pos (by simp [same])]
      simp only [lookup]
      rw [ite_eq_right (Ne.symm same)]
      exact ih

theorem get_remove_other [DecidableEq κ] (m : Map κ ν) (key other : κ) (differ : other ≠ key) :
    (m.remove key).get other = m.get other := by
  show lookup other (m.entries.filter _) = lookup other m.entries
  induction m.entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    by_cases same : k = key
    · rw [List.filter_cons_of_neg (by simp [same])]
      simp only [lookup]
      rw [ite_eq_right (same ▸ differ)]
      exact ih
    · rw [List.filter_cons_of_pos (by simp [same])]
      simp only [lookup]
      rw [ih]

end Map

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

/-- A step that gave a value, and what comes after it. -/
theorem ok_bind {α β : Type} (a : α) (f : α → M β) : Bind.bind (m := M) (some (.ok a)) f = f a := rfl

theorem checked_eq_ok (n v : Int) :
    checked n = some (.ok v) ↔ (smallest ≤ n ∧ n ≤ largest) ∧ n = v := by
  unfold checked
  split
  · rw [pure_ok]; simp [*]
  · exact ⟨nofun, fun h => absurd h.1 ‹_›⟩

/-!
For proofs about effects: what each step does from a state `s`.
-/

theorem bind_run {σ ε α β : Type} (x : E σ ε α) (f : α → E σ ε β) (s : σ) :
    (x >>= f) s = Option.bind (x s) (fun (r, t) =>
      match r with
      | .ok a => f a t
      | .error why => some (.error why, t)) := by
  show Option.bind (x s) _ = Option.bind (x s) _
  congr 1
  funext ⟨r, t⟩
  cases r <;> rfl

theorem pure_run {σ ε α : Type} (a : α) (s : σ) : (pure a : E σ ε α) s = some (.ok a, s) := rfl

theorem read_run {σ L ε α : Type} (get : L → α) (s : σ) (l : L) :
    (read get : E (σ × L) ε α) (s, l) = some (.ok (get l), (s, l)) := rfl

theorem write_run {σ L ε : Type} (put : L → L) (s : σ) (l : L) :
    (write put : E (σ × L) ε Unit) (s, l) = some (.ok (), (s, put l)) := rfl

/-- A step that uses no effects, such as arithmetic. -/
theorem lift_run {σ ε α : Type} (x : M α) (s : σ) :
    (liftM x : E σ ε α) s = Option.map (fun r => (r.mapError Why.stop, s)) x := rfl

theorem handling_run {σ ε L A α : Type} (init : L) (body : E (σ × L) (ε ⊕ A) α)
    (final : A → E (σ × L) ε α) (s : σ) :
    handling init body final s = (body (s, init)).bind (fun (r, t) =>
      match r with
      | .ok v => some (.ok v, t.1)
      | .error (.stop why) => some (.error (.stop why), t.1)
      | .error (.raised (.inl what)) => some (.error (.raised what), t.1)
      | .error (.raised (.inr what)) => Option.map (fun (r, u) => (r, u.1)) (final what t)) := rfl

theorem run_eq {α : Type} (x : E Unit Empty α) :
    run x = Option.map (fun (r, _) => r.mapError (fun
      | .stop why => why
      | .raised what => nomatch what)) (x ()) := rfl

/-!
For proofs about loops. The compiler walks a list by calling itself with the next
index, so a proof about such a function goes by `Steps.upto`, and at each turn
needs what reading the list and adding one give. `open Trellis.Steps` to use these.
-/

namespace Steps

/-- What holds past the end of a list, and at each place if it holds at the next, holds everywhere. -/
theorem upto {P : Nat → Prop} (size : Nat) (past : ∀ n, size ≤ n → P n)
    (step : ∀ n, n < size → P (n + 1) → P n) : ∀ n, P n := by
  intro n
  induction left : size - n generalizing n with
  | zero => exact past n (by omega)
  | succ k more => exact step n (by omega) (more (n + 1) (by omega))

/-- The two tests a loop makes of its index, past the end. -/
theorem at_end {α : Type} (list : List α) (n : Nat) (h : list.length ≤ n) :
    ¬ (n : Int) < 0 ∧ (n : Int) ≥ Trellis.length list := by
  unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega

/-- The same tests inside the list. -/
theorem inside {α : Type} (list : List α) (n : Nat) (h : n < list.length) :
    ¬ (n : Int) < 0 ∧ ¬ (n : Int) ≥ Trellis.length list := by
  unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega

theorem index_of {α : Type} (list : List α) (n : Nat) (v : α) (h : list[n]? = some v) :
    Trellis.index list (n : Int) = some (.ok v) := by
  unfold Trellis.index
  have : ¬ (n : Int) < 0 := by omega
  simp [this, h]
  rfl

theorem index_ok {α : Type} (list : List α) (at' : Int) (v : α) (h : Trellis.index list at' = some (.ok v)) :
    0 ≤ at' ∧ list[at'.toNat]? = some v := by
  unfold Trellis.index at h
  split at h
  · exact absurd h nofun
  · split at h
    · rw [pure_ok] at h; subst h; exact ⟨by omega, ‹_›⟩
    · exact absurd h nofun

theorem add_ok (a b v : Int) (h : Trellis.add a b = some (.ok v)) : v = a + b :=
  ((checked_eq_ok _ _).mp h).2.symm

/-- The next index of a loop. -/
theorem next_ok (n : Nat) (v : Int) (h : Trellis.add (n : Int) 1 = some (.ok v)) : v = ((n + 1 : Nat) : Int) := by
  have := add_ok _ _ _ h; omega

/-- A step among effects that gave a value, and what comes after it. -/
theorem then_ok {σ ε α β : Type} {x : E σ ε α} {f : α → E σ ε β} {s t : σ} {b : β}
    (h : (x >>= f) s = some (.ok b, t)) : ∃ a u, x s = some (.ok a, u) ∧ f a u = some (.ok b, t) := by
  rw [bind_run] at h
  cases e : x s with
  | none => rw [e] at h; cases h
  | some q =>
    obtain ⟨r, u⟩ := q
    rw [e] at h
    cases r with
    | error _ => cases h
    | ok a => exact ⟨a, u, rfl, h⟩

/-- A step that uses no effects, taken among effects. -/
theorem lifted_ok {σ ε α : Type} {x : M α} {a : α} {s t : σ}
    (h : (liftM x : E σ ε α) s = some (.ok a, t)) : x = some (.ok a) := by
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r => cases r <;> cases h <;> rfl

/-- `map` with a function that only gives a value. -/
theorem map_on {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → m β) (g : α → β)
    (list : List α) (same : ∀ a ∈ list, f a = pure (g a)) : Trellis.map (m := m) list f = pure (list.map g) := by
  show list.mapM f = _
  induction list with
  | nil => rfl
  | cons a rest ih =>
    rw [List.mapM_cons, same a List.mem_cons_self, pure_bind,
      ih (fun b m => same b (List.mem_cons_of_mem _ m)), pure_bind]
    rfl

theorem all_ok {α : Type} (list : List α) (test : α → M Bool)
    (h : Trellis.all (m := M) list test = some (.ok true)) : ∀ x ∈ list, test x = some (.ok true) := by
  unfold Trellis.all at h
  induction list with
  | nil => simp
  | cons a rest ih =>
    rw [List.allM, bind_ok] at h
    obtain ⟨b, hb, h⟩ := h
    cases b with
    | false => rw [pure_ok] at h; cases h
    | true =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact ih h x hx

end Steps

end Trellis
