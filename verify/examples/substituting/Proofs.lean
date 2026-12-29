import Model
set_option linter.unusedSimpArgs false
open Trellis

/-!
`substitute` puts the type given for each type parameter wherever the parameter
stands, the types of effects among them, and changes nothing else.
-/

theorem all_pure {α : Type} (p : α → Bool) (list : List α) :
    Trellis.all (m := Trellis.M) list (fun x => pure (p x)) = pure (list.all p) := by
  unfold Trellis.all
  induction list with
  | nil => rfl
  | cons x rest ih => rw [List.allM_cons, pure_bind, List.all_cons]; cases p x <;> simp [ih]

theorem filter_pure {α : Type} (p : α → Bool) (list : List α) :
    Trellis.filter (m := Trellis.M) list (fun x => pure (p x)) = pure (list.filter p) := by
  have aux : ∀ (rest done : List α), List.filterAuxM (m := Trellis.M) (fun x => pure (p x)) rest done =
      pure ((rest.filter p).reverse ++ done) := by
    intro rest
    induction rest with
    | nil => intro done; rfl
    | cons x more ih =>
      intro done
      rw [List.filterAuxM, pure_bind, ih, List.filter_cons]
      cases p x <;> simp
  unfold Trellis.filter List.filterM
  rw [aux, pure_bind, List.append_nil, List.reverse_reverse]

abbrev Entries := List (Text × Bool)

theorem place_mem (key : Trellis.Text) (value : Bool) (es : Entries) (x : Trellis.Text) :
    x ∈ (Trellis.Map.place key value es).map Prod.fst ↔ x = key ∨ x ∈ es.map Prod.fst := by
  induction es with
  | nil => simp [Trellis.Map.place]
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    unfold Trellis.Map.place
    by_cases same : key = k
    · subst same; simp
    by_cases before : key < k
    · simp [same, before]
    · rw [ite_eq_right same, ite_eq_right before, List.map_cons, List.mem_cons, ih, List.map_cons, List.mem_cons]
      exact or_left_comm

/-- What `sortedNames` gives. -/
def names (list : List Trellis.Text) (start : Trellis.Map Trellis.Text Bool) : Trellis.Map Trellis.Text Bool :=
  list.foldl (fun seen name => seen.set name true) start

theorem names_mem (list : List Trellis.Text) (start : Trellis.Map Trellis.Text Bool) (x : Trellis.Text) :
    x ∈ (names list start).keys ↔ x ∈ list ∨ x ∈ start.keys := by
  induction list generalizing start with
  | nil => simp [names]
  | cons n rest ih =>
    have := ih (start.set n true)
    unfold names at this ⊢
    rw [List.foldl_cons, this, List.mem_cons]
    have one : x ∈ (start.set n true).keys ↔ x = n ∨ x ∈ start.keys := place_mem n true start.entries x
    rw [one]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

abbrev sorted (list : List Trellis.Text) : List Trellis.Text := (names list Trellis.Map.empty).keys

theorem sorted_is (list : List Trellis.Text) : «util».«sortedNames» list = pure (sorted list) := by
  unfold «util».«sortedNames» Trellis.fold
  simp only [bind_pure_comp, List.foldlM_pure, map_pure]
  rfl

theorem sorted_mem (list : List Trellis.Text) (x : Trellis.Text) : x ∈ sorted list ↔ x ∈ list := by
  rw [names_mem]
  simp [Trellis.Map.keys, Trellis.Map.empty]


theorem union_is (a b : List Text) : «util».«union» a b = pure (sorted (a ++ b)) := by
  unfold «util».«union»
  simp only [sorted_is, bind_pure, pure_bind]

abbrev Ty := «shapes».«Type»
abbrev Arg := «shapes».«Argument»
abbrev Fld := «shapes».«Field»
abbrev Eff := «shapes».«Effects»
abbrev EffA := «shapes».«EffectArgs»
abbrev Giv := «record name stands» Text Ty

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

theorem index_ok {α : Type} (list : List α) (at' : Int) (v : α) (h : Trellis.index list at' = some (.ok v)) :
    0 ≤ at' ∧ list[at'.toNat]? = some v := by
  unfold Trellis.index at h
  split at h
  · cases h
  · cases got : list[at'.toNat]? with
    | some w => rw [got] at h; cases h; exact ⟨by omega, rfl⟩
    | none => rw [got] at h; cases h

theorem add_ok (a b v : Int) (h : Trellis.add a b = some (.ok v)) : v = a + b :=
  ((checked_eq_ok _ _).mp h).2.symm

theorem lifted_ok {σ ε α : Type} {x : M α} {a : α} {s t : σ}
    (h : (liftM x : E σ ε α) s = some (.ok a, t)) : x = some (.ok a) := by
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r => cases r <;> cases h <;> rfl

theorem run_handled {α : Type} (body : E (Unit × Unit) (Empty ⊕ Empty) α)
    (final : Empty → E (Unit × Unit) Empty α) (v : α)
    (h : run (handling (σ := Unit) (ε := Empty) (L := Unit) (A := Empty) () body final) = some (.ok v)) :
    ∃ t, body ((), ()) = some (.ok v, t) := by
  rw [run_eq, handling_run] at h
  cases e : body ((), ()) with
  | none => rw [e] at h; cases h
  | some q =>
    obtain ⟨r, t⟩ := q
    rw [e] at h
    cases r with
    | ok a =>
      cases h
      exact ⟨t, rfl⟩
    | error why =>
      cases why with
      | stop why => cases h
      | raised what => rcases what with x | x <;> exact nomatch x

/-- `map` under effects gives one result for each item, worked out by `f`. -/
theorem map_ok {σ ε α β : Type} (f : α → E σ ε β) : ∀ (list : List α) (s t : σ) (out : List β),
    Trellis.map (m := E σ ε) list f s = some (.ok out, t) →
    out.length = list.length ∧ ∀ (i : Nat) a b, list[i]? = some a → out[i]? = some b →
      ∃ s1 s2, f a s1 = some (.ok b, s2) := by
  intro list
  induction list with
  | nil =>
    intro s t out h
    change (List.mapM f [] : E σ ε (List β)) s = _ at h
    rw [List.mapM_nil] at h
    cases h
    exact ⟨rfl, fun i a b ha _ => by simp at ha⟩
  | cons x rest ih =>
    intro s t out h
    change (List.mapM f (x :: rest) : E σ ε (List β)) s = _ at h
    rw [List.mapM_cons] at h
    obtain ⟨y, u, hy, h⟩ := then_ok h
    obtain ⟨ys, v, hys, h⟩ := then_ok h
    cases h
    obtain ⟨len, each⟩ := ih _ _ _ hys
    refine ⟨by simp [len], fun i a b ha hb => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
      subst ha; subst hb; exact ⟨_, _, hy⟩
    | succ n => exact each n a b (by simpa using ha) (by simpa using hb)

/-- A claim function that walks two lists by position is true where each pair is. -/
theorem walk_true {α : Type} (before after : List α) (walk : Int → M Bool) (Good : α → α → Prop)
    (done : ∀ at' : Int, at' ≥ Trellis.length before → 0 ≤ at' → walk at' = pure true)
    (step : ∀ (at' : Int) (r : Bool), 0 ≤ at' → at'.toNat < before.length → walk at' = some (.ok r) →
      (∀ a b, before[at'.toNat]? = some a → after[at'.toNat]? = some b → Good a b) →
      at'.toNat < after.length → walk (at' + 1) = some (.ok r) ∨ r = true)
    (long : after.length = before.length)
    (good : ∀ (i : Nat) a b, before[i]? = some a → after[i]? = some b → Good a b)
    (at' : Int) (r : Bool) (low : 0 ≤ at') (h : walk at' = some (.ok r)) : r = true := by
  induction size : before.length - at'.toNat generalizing at' with
  | zero =>
    rw [done at' (by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega) low, pure_ok] at h
    exact h.symm
  | succ k ih =>
    rcases step at' r low (by omega) h (good _) (by omega) with next | yes
    · exact ih (at' + 1) (by omega) next (by omega)
    · exact yes

theorem all_contains (list other : List Text) (within : ∀ x ∈ list, x ∈ other) :
    Trellis.all (m := Trellis.M) list (fun one => pure (List.contains other one)) = pure true := by
  rw [all_pure]
  congr 1
  rw [List.all_eq_true]
  intro x mem
  simpa using within x mem

theorem sameNames_true (a b : List Text) (same : ∀ x, x ∈ a ↔ x ∈ b) :
    «claims».«sameNames» a b = pure true := by
  unfold «claims».«sameNames»
  rw [all_contains a b (fun x h => (same x).mp h), all_contains b a (fun x h => (same x).mpr h)]
  simp

/-- The handler the claim gives has no variable bound, so `prune` gives back what it is given. -/
def Unbound {σ ε : Type} (H : «types».«Types».Ops σ ε) : Prop :=
  ∀ (at' : Int) (s t : σ) v, H.«variable» at' s = some (.ok v, t) → v.«bound» = none

theorem prune_same {σ ε : Type} (H : «types».«Types».Ops σ ε) (unbound : Unbound H) (k out : Ty) (s t : σ)
    (h : «types».«prune» H k s = some (.ok out, t)) : out = k := by
  rw [«types».«prune».eq_def] at h
  cases k with
  | «TVar» id =>
    dsimp only at h
    try simp only [bind_pure, pure_bind] at h
    obtain ⟨v, u, hv, h⟩ := then_ok h
    have none_ := unbound _ _ _ _ hv
    rw [none_, «types».«followed»] at h
    try dsimp only at h
    try simp only [bind_pure, pure_bind] at h
    cases h; rfl
  | _ => dsimp only at h; (try simp only [bind_pure, pure_bind] at h); cases h; rfl

/-- What a list of held names becomes when no effect parameter is given. -/
theorem held_ok (items : List Text) : ∀ (passed held : List Text) (metas : List Int) (args : List EffA) (out : Eff),
    «types».«substituteHeld» items Map.empty (.«Effects» passed held metas args) = some (.ok out) →
    ∃ kept, out = .«Effects» passed kept metas args ∧ ∀ x, x ∈ kept ↔ x ∈ held ∨ x ∈ items := by
  induction items with
  | nil =>
    intro passed held metas args out h
    rw [«types».«substituteHeld»] at h
    simp only [bind_pure, pure_bind, pure_ok] at h
    subst h
    exact ⟨held, rfl, by simp⟩
  | cons x rest ih =>
    intro passed held metas args out h
    rw [«types».«substituteHeld»] at h
    simp only [bind_pure, pure_bind, Map.get_empty] at h
    have added : «types».«addEffect» (.«Effects» passed held metas args) x none
        = pure (.«Effects» passed (sorted (held ++ [x])) metas args) := by
      simp [«types».«addEffect», union_is]
    rw [added, pure_bind] at h
    obtain ⟨kept, is, mem⟩ := ih _ _ _ _ _ h
    refine ⟨kept, is, fun y => ?_⟩
    rw [mem, sorted_mem]
    simp [or_assoc]

/-- What has to hold of one type, or one list of effects, and what stands for it. -/
def Right (gv : List Giv) (a b : Ty) : Prop := ∀ r, «claims».«fills» a b gv = some (.ok r) → r = true

def RightE (gv : List Giv) (a b : Eff) : Prop := ∀ r, «claims».«fillsEffects» a b gv = some (.ok r) → r = true

theorem fillsAll_true (gv : List Giv) (before after : List Ty) (long : after.length = before.length)
    (good : ∀ (i : Nat) a b, before[i]? = some a → after[i]? = some b → Right gv a b)
    (r : Bool) (h : «claims».«fillsAll» before after gv 0 = some (.ok r)) : r = true := by
  refine walk_true before after (fun at' => «claims».«fillsAll» before after gv at') (Right gv)
    ?_ ?_ long good 0 r (by omega) h
  · intro at' high low
    have low' : ¬ at' < 0 := by omega
    show «claims».«fillsAll» before after gv at' = pure true
    rw [«claims».«fillsAll»]
    simp [low', high]
  · intro at' r low small h here smallA
    have low' : ¬ at' < 0 := by omega
    have high : ¬ at' ≥ Trellis.length before := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have highA : ¬ at' ≥ Trellis.length after := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«fillsAll»] at h
    simp only [low', high, highA, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨a, ha, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨cond, hcond, h⟩ := (bind_ok _ _ _).mp h
    have yes := here a b (index_ok _ _ _ ha).2 (index_ok _ _ _ hb).2 _ hcond
    subst yes
    simp only [ite_true] at h
    obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ hsum
    exact Or.inl h

/-- What has to hold of one argument of a constructor. -/
def RightA (gv : List Giv) : Arg → Arg → Prop
  | .«ArgumentType» k, b => ∀ f, b = .«ArgumentType» f → Right gv k f
  | .«ArgumentEffects» e, b => ∀ u, b = .«ArgumentEffects» u → RightE gv e u

def SameSort : Arg → Arg → Prop
  | .«ArgumentType» _, b => ∃ f, b = .«ArgumentType» f
  | .«ArgumentEffects» _, b => ∃ u, b = .«ArgumentEffects» u

theorem fillsArguments_true (gv : List Giv) (before after : List Arg) (long : after.length = before.length)
    (good : ∀ (i : Nat) a b, before[i]? = some a → after[i]? = some b → RightA gv a b ∧ SameSort a b)
    (r : Bool) (h : «claims».«fillsArguments» before after gv 0 = some (.ok r)) : r = true := by
  refine walk_true before after (fun at' => «claims».«fillsArguments» before after gv at')
    (fun a b => RightA gv a b ∧ SameSort a b) ?_ ?_ long good 0 r (by omega) h
  · intro at' high low
    have low' : ¬ at' < 0 := by omega
    show «claims».«fillsArguments» before after gv at' = pure true
    rw [«claims».«fillsArguments»]
    simp [low', high]
  · intro at' r low small h here smallA
    have low' : ¬ at' < 0 := by omega
    have high : ¬ at' ≥ Trellis.length before := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have highA : ¬ at' ≥ Trellis.length after := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«fillsArguments»] at h
    simp only [low', high, highA, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨a, ha, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨cond, hcond, h⟩ := (bind_ok _ _ _).mp h
    have gotA := (index_ok _ _ _ ha).2
    have yes : cond = true := by
      cases a with
      | «ArgumentType» k =>
        dsimp only at hcond
        obtain ⟨b, hb, hcond⟩ := (bind_ok _ _ _).mp hcond
        obtain ⟨is, sort⟩ := here _ b gotA (index_ok _ _ _ hb).2
        obtain ⟨f, rfl⟩ := sort
        exact is f rfl _ hcond
      | «ArgumentEffects» e =>
        dsimp only at hcond
        obtain ⟨b, hb, hcond⟩ := (bind_ok _ _ _).mp hcond
        obtain ⟨is, sort⟩ := here _ b gotA (index_ok _ _ _ hb).2
        obtain ⟨u, rfl⟩ := sort
        exact is u rfl _ hcond
    subst yes
    simp only [ite_true] at h
    obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ hsum
    exact Or.inl h

def RightF (gv : List Giv) : Fld → Fld → Prop
  | .«Field» name k, .«Field» other f => other = name ∧ Right gv k f

theorem fillsFields_true (gv : List Giv) (before after : List Fld) (long : after.length = before.length)
    (good : ∀ (i : Nat) a b, before[i]? = some a → after[i]? = some b → RightF gv a b)
    (r : Bool) (h : «claims».«fillsFields» before after gv 0 = some (.ok r)) : r = true := by
  refine walk_true before after (fun at' => «claims».«fillsFields» before after gv at') (RightF gv)
    ?_ ?_ long good 0 r (by omega) h
  · intro at' high low
    have low' : ¬ at' < 0 := by omega
    show «claims».«fillsFields» before after gv at' = pure true
    rw [«claims».«fillsFields»]
    simp [low', high]
  · intro at' r low small h here smallA
    have low' : ¬ at' < 0 := by omega
    have high : ¬ at' ≥ Trellis.length before := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have highA : ¬ at' ≥ Trellis.length after := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«fillsFields»] at h
    simp only [low', high, highA, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨a, ha, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨cond, hcond, h⟩ := (bind_ok _ _ _).mp h
    have gotA := (index_ok _ _ _ ha).2
    obtain ⟨name, k⟩ := a
    dsimp only at hcond
    obtain ⟨b, hb, hcond⟩ := (bind_ok _ _ _).mp hcond
    have is := here _ b gotA (index_ok _ _ _ hb).2
    obtain ⟨other, f⟩ := b
    obtain ⟨same, right⟩ := is
    subst same
    dsimp only at hcond
    have names : (other == other) = true := by simp
    rw [ite_eq_left names] at hcond
    have yes := right _ hcond
    subst yes
    simp only [ite_true] at h
    obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ hsum
    exact Or.inl h

def RightG (gv : List Giv) : EffA → EffA → Prop
  | .«EffectArgs» id args, .«EffectArgs» other filled => other = id ∧ filled.length = args.length ∧
      ∀ (i : Nat) a b, args[i]? = some a → filled[i]? = some b → Right gv a b

theorem fillsGiven_true (gv : List Giv) (before after : List EffA) (long : after.length = before.length)
    (good : ∀ (i : Nat) a b, before[i]? = some a → after[i]? = some b → RightG gv a b)
    (r : Bool) (h : «claims».«fillsGiven» before after gv 0 = some (.ok r)) : r = true := by
  refine walk_true before after (fun at' => «claims».«fillsGiven» before after gv at') (RightG gv)
    ?_ ?_ long good 0 r (by omega) h
  · intro at' high low
    have low' : ¬ at' < 0 := by omega
    show «claims».«fillsGiven» before after gv at' = pure true
    rw [«claims».«fillsGiven»]
    simp [low', high]
  · intro at' r low small h here smallA
    have low' : ¬ at' < 0 := by omega
    have high : ¬ at' ≥ Trellis.length before := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have highA : ¬ at' ≥ Trellis.length after := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«fillsGiven»] at h
    simp only [low', high, highA, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨a, ha, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨cond, hcond, h⟩ := (bind_ok _ _ _).mp h
    have gotA := (index_ok _ _ _ ha).2
    obtain ⟨id, args⟩ := a
    dsimp only at hcond
    obtain ⟨b, hb, hcond⟩ := (bind_ok _ _ _).mp hcond
    have is := here _ b gotA (index_ok _ _ _ hb).2
    obtain ⟨other, filled⟩ := b
    obtain ⟨same, len, right⟩ := is
    subst same
    dsimp only at hcond
    have names : (other == other) = true := by simp
    have lens : (Trellis.length filled == Trellis.length args) = true := by
      simp [Trellis.length, len]
    simp only [names, lens, ite_true, pure_bind] at hcond
    have yes : cond = true := by
      exact fillsAll_true gv args filled len right _ hcond
    subst yes
    simp only [ite_true] at h
    obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ hsum
    exact Or.inl h

def lookG (gv : List Giv) (name : Text) : Option Ty :=
  (gv.reverse.find? (fun g => g.«name» == name)).map (·.«stands»)

theorem givenFor_ok (gv : List Giv) (name : Text) (at' : Int) (r : Option Ty)
    (high : at' < Trellis.length gv)
    (h : «claims».«givenFor» gv name at' = some (.ok r)) : r = lookG (gv.take (at' + 1).toNat) name := by
  induction size : (at' + 1).toNat generalizing at' with
  | zero =>
    have low : at' < 0 := by omega
    rw [«claims».«givenFor»] at h
    simp only [low, decide_true, ite_true, pure_bind, pure_ok] at h
    subst h; simp [lookG]
  | succ k ih =>
    have low : ¬ at' < 0 := by omega
    have high' : ¬ at' ≥ Trellis.length gv := by omega
    rw [«claims».«givenFor»] at h
    simp only [low, high', decide_false, Bool.false_eq_true, ite_false, pure_bind] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨_, got⟩ := index_ok _ _ _ hhere
    have place : at'.toNat = k := by omega
    rw [place] at got
    obtain ⟨small, same⟩ := List.getElem?_eq_some_iff.mp got
    have snoc : gv.take (k + 1) = gv.take k ++ [here] := by
      rw [← same, List.take_succ_eq_append_getElem small]
    rw [snoc]
    unfold lookG
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.find?_cons]
    cases e : here.«name» == name
    · simp only [e, Bool.false_eq_true, ite_false] at h
      obtain ⟨before, hbefore, h⟩ := (bind_ok _ _ _).mp h
      have step : before = at' - 1 := by
        unfold Trellis.sub at hbefore
        exact ((checked_eq_ok _ _).mp hbefore).2.symm
      subst step
      have := ih (at' - 1) (by omega) h (by omega)
      simpa [lookG] using this
    · simp only [e, ite_true] at h
      obtain ⟨again, hagain, h⟩ := (bind_ok _ _ _).mp h
      rw [hhere] at hagain
      cases hagain
      rw [pure_ok] at h
      subst h; rfl

theorem givenFor_all (gv : List Giv) (name : Text) (at' : Int) (r : Option Ty)
    (last : Trellis.sub (Trellis.length gv) 1 = some (.ok at'))
    (h : «claims».«givenFor» gv name at' = some (.ok r)) : r = lookG gv name := by
  have place : at' = Trellis.length gv - 1 := by
    unfold Trellis.sub at last
    exact ((checked_eq_ok _ _).mp last).2.symm
  have len : Trellis.length gv = (gv.length : Int) := rfl
  rw [givenFor_ok gv name at' r (by omega) h, List.take_of_length_le (by omega)]

theorem types_get (gv : List Giv) (types : Map Text Ty) (name : Text) :
    (gv.foldl (fun found one => found.set one.«name» one.«stands») types).get name
      = (lookG gv name).or (types.get name) := by
  induction gv generalizing types with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons, ih]
    unfold lookG
    rw [List.reverse_cons, List.find?_append]
    cases rest.reverse.find? (fun g => g.«name» == name) with
    | some x => rfl
    | none =>
      simp only [Option.map_none, Option.none_or, List.find?_cons, List.find?_nil]
      by_cases same : name = a.«name»
      · subst same; simp [Map.get_set_self]
      · have : (a.«name» == name) = false := by simpa using fun h => same h.symm
        rw [Map.get_set_other _ _ _ _ same, this]
        rfl

/-! One lemma for each form of a type. -/

theorem right_var (gv : List Giv) (i : Int) : Right gv (.«TVar» i) (.«TVar» i) := by
  intro r h
  rw [«claims».«fills».eq_def] at h
  dsimp only at h
  have same : (i == i) = true := by simp
  simp only [same, bind_pure, pure_bind, pure_ok] at h
  exact h.symm

theorem right_rigid (gv : List Giv) (name : Text) (none_ : lookG gv name = none) :
    Right gv (.«TRigid» name) (.«TRigid» name) := by
  intro r h
  rw [«claims».«fills».eq_def] at h
  dsimp only at h
  try simp only [bind_pure, pure_bind] at h
  obtain ⟨last, hlast, h⟩ := (bind_ok _ _ _).mp h
  obtain ⟨found, hfound, h⟩ := (bind_ok _ _ _).mp h
  have is := givenFor_all _ _ _ _ hlast hfound
  rw [none_] at is
  subst is
  dsimp only at h
  have same : (name == name) = true := by simp
  simp only [same, bind_pure, pure_bind, pure_ok] at h
  exact h.symm

theorem right_given (gv : List Giv) (name : Text) (u after : Ty) (some_ : lookG gv name = some u)
    (right : Right [] u after) : Right gv (.«TRigid» name) after := by
  intro r h
  rw [«claims».«fills».eq_def] at h
  dsimp only at h
  try simp only [bind_pure, pure_bind] at h
  obtain ⟨last, hlast, h⟩ := (bind_ok _ _ _).mp h
  obtain ⟨found, hfound, h⟩ := (bind_ok _ _ _).mp h
  have is := givenFor_all _ _ _ _ hlast hfound
  rw [some_] at is
  subst is
  dsimp only at h
  exact right r h

theorem right_con (gv : List Giv) (name : Text) (before after : List Arg) (long : after.length = before.length)
    (good : ∀ (i : Nat) a b, before[i]? = some a → after[i]? = some b → RightA gv a b ∧ SameSort a b) :
    Right gv (.«TCon» name before) (.«TCon» name after) := by
  intro r h
  rw [«claims».«fills».eq_def] at h
  dsimp only at h
  have names : (name == name) = true := by simp
  have lens : (Trellis.length after == Trellis.length before) = true := by simp [Trellis.length, long]
  simp only [names, lens, ite_true, pure_bind, bind_pure] at h
  exact fillsArguments_true gv before after long good r h

theorem right_record (gv : List Giv) (before after : List Fld) (long : after.length = before.length)
    (good : ∀ (i : Nat) a b, before[i]? = some a → after[i]? = some b → RightF gv a b) :
    Right gv (.«TRecord» before) (.«TRecord» after) := by
  intro r h
  rw [«claims».«fills».eq_def] at h
  dsimp only at h
  have lens : (Trellis.length after == Trellis.length before) = true := by simp [Trellis.length, long]
  simp only [lens, ite_true, pure_bind, bind_pure] at h
  exact fillsFields_true gv before after long good r h

theorem right_fun (gv : List Giv) (params params' : List Ty) (result result' : Ty) (used used' : Eff)
    (long : params'.length = params.length)
    (good : ∀ (i : Nat) a b, params[i]? = some a → params'[i]? = some b → Right gv a b)
    (gives : Right gv result result') (effects : RightE gv used used') :
    Right gv (.«TFun» params result used) (.«TFun» params' result' used') := by
  intro r h
  rw [«claims».«fills».eq_def] at h
  dsimp only at h
  have lens : (Trellis.length params' == Trellis.length params) = true := by simp [Trellis.length, long]
  simp only [lens, ite_true, pure_bind, bind_pure] at h
  obtain ⟨all_, hall, h⟩ := (bind_ok _ _ _).mp h
  have yes := fillsAll_true gv params params' long good _ hall
  subst yes
  simp only [ite_true] at h
  obtain ⟨one, hone, h⟩ := (bind_ok _ _ _).mp h
  have yes := gives _ hone
  subst yes
  simp only [ite_true] at h
  exact effects r h

theorem right_effects (gv : List Giv) (passed held kept : List Text) (metas : List Int) (args args' : List EffA)
    (same : ∀ x, x ∈ held ↔ x ∈ kept) (long : args'.length = args.length)
    (good : ∀ (i : Nat) a b, args[i]? = some a → args'[i]? = some b → RightG gv a b) :
    RightE gv (.«Effects» passed held metas args) (.«Effects» passed kept metas args') := by
  intro r h
  rw [«claims».«fillsEffects».eq_def] at h
  dsimp only at h
  have lens : (Trellis.length args' == Trellis.length args) = true := by simp [Trellis.length, long]
  have metaLens : (Trellis.length metas == Trellis.length metas) = true := by simp
  have contained : Trellis.all (m := Trellis.M) metas (fun one => pure (List.contains metas one)) = pure true := by
    rw [all_pure]
    congr 1
    rw [List.all_eq_true]
    intro x mem
    simpa using mem
  simp only [sameNames_true passed passed (fun _ => Iff.rfl), sameNames_true held kept same, metaLens,
    contained, lens, ite_true, pure_bind, bind_pure] at h
  exact fillsGiven_true gv args args' long good r h

/-! A type stands for itself. -/

theorem same_both : ∀ n : Nat, (∀ k : Ty, sizeOf k = n → Right [] k k) ∧ (∀ e : Eff, sizeOf e = n → RightE [] e e) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    have types : ∀ k : Ty, sizeOf k < n → Right [] k k := fun k h => (smaller _ h).1 k rfl
    have effects : ∀ e : Eff, sizeOf e < n → RightE [] e e := fun e h => (smaller _ h).2 e rfl
    have twice : ∀ {α : Type} (l : List α) (i : Nat) (a b : α), l[i]? = some a → l[i]? = some b → b = a ∧ a ∈ l := by
      intro α l i a b ha hb
      rw [ha] at hb
      exact ⟨(Option.some.inj hb).symm, List.mem_of_getElem? ha⟩
    refine ⟨fun k size => ?_, fun e size => ?_⟩
    · cases k with
      | «TVar» i => exact right_var _ _
      | «TRigid» name => exact right_rigid _ _ rfl
      | «TCon» name args =>
        refine right_con _ _ _ _ rfl (fun i a b ha hb => ?_)
        obtain ⟨rfl, mem⟩ := twice _ _ _ _ ha hb
        have small := List.sizeOf_lt_of_mem mem
        cases b with
        | «ArgumentType» t =>
          refine ⟨fun f is => ?_, ⟨t, rfl⟩⟩
          cases is
          exact types t (by simp at small size; omega)
        | «ArgumentEffects» u =>
          refine ⟨fun f is => ?_, ⟨u, rfl⟩⟩
          cases is
          exact effects u (by simp at small size; omega)
      | «TRecord» fields =>
        refine right_record _ _ _ rfl (fun i a b ha hb => ?_)
        obtain ⟨rfl, mem⟩ := twice _ _ _ _ ha hb
        have small := List.sizeOf_lt_of_mem mem
        obtain ⟨name, t⟩ := b
        exact ⟨rfl, types t (by simp at small size; omega)⟩
      | «TFun» params result used =>
        refine right_fun _ _ _ _ _ _ _ rfl (fun i a b ha hb => ?_)
          (types result (by simp at size; omega)) (effects used (by simp at size; omega))
        obtain ⟨rfl, mem⟩ := twice _ _ _ _ ha hb
        have small := List.sizeOf_lt_of_mem mem
        exact types b (by simp at size; omega)
    · obtain ⟨passed, held, metas, args⟩ := e
      refine right_effects _ _ _ _ _ _ _ (fun _ => Iff.rfl) rfl (fun i a b ha hb => ?_)
      obtain ⟨rfl, mem⟩ := twice _ _ _ _ ha hb
      have small := List.sizeOf_lt_of_mem mem
      obtain ⟨id, ts⟩ := b
      refine ⟨rfl, rfl, fun j x y hx hy => ?_⟩
      obtain ⟨rfl, mem'⟩ := twice _ _ _ _ hx hy
      have small' := List.sizeOf_lt_of_mem mem'
      exact types y (by simp at small size; omega)

/-! What `substitute` gives. -/

theorem filled_both {σ ε : Type} (H : «types».«Types».Ops σ ε) (unbound : Unbound H) (gv : List Giv)
    (tys : Map Text Ty) (is : ∀ name, tys.get name = lookG gv name) :
    ∀ n : Nat,
      (∀ k : Ty, sizeOf k = n → ∀ s t out, «types».«substitute» H k tys Map.empty s = some (.ok out, t) →
        Right gv k out) ∧
      (∀ e : Eff, sizeOf e = n → ∀ s t out, «types».«substituteEffects» H e tys Map.empty s = some (.ok out, t) →
        RightE gv e out) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    have typ : ∀ k : Ty, sizeOf k < n → ∀ s t out, «types».«substitute» H k tys Map.empty s = some (.ok out, t) →
        Right gv k out := fun k h => (smaller _ h).1 k rfl
    have eff : ∀ e : Eff, sizeOf e < n → ∀ s t out,
        «types».«substituteEffects» H e tys Map.empty s = some (.ok out, t) → RightE gv e out :=
      fun e h => (smaller _ h).2 e rfl
    refine ⟨fun k size s t out run => ?_, fun e size s t out run => ?_⟩
    · rw [«types».«substitute».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨found, u1, hprune, run⟩ := then_ok run
      have found_is := prune_same H unbound _ _ _ _ hprune
      rw [found_is] at run
      cases k with
      | «TVar» i =>
        dsimp only at run
        try simp only [bind_pure, pure_bind] at run
        cases run
        exact right_var _ _
      | «TRigid» name =>
        dsimp only at run
        try simp only [bind_pure, pure_bind] at run
        rw [is, «types».«replaced».eq_def] at run
        cases e : lookG gv name with
        | none =>
          rw [e] at run
          cases run
          exact right_rigid _ _ e
        | some u =>
          rw [e] at run
          cases run
          exact right_given _ _ _ _ e ((same_both _).1 _ rfl)
      | «TCon» name args =>
        dsimp only at run
        try simp only [bind_pure, pure_bind] at run
        obtain ⟨args', u2, hmap, run⟩ := then_ok run
        cases run
        obtain ⟨long, each⟩ := map_ok _ _ _ _ _ hmap
        refine right_con _ _ _ _ long (fun i a b ha hb => ?_)
        obtain ⟨s1, s2, one⟩ := each i a b ha hb
        have small := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
        unfold «types».«substituteArgument» at one
        cases a with
        | «ArgumentType» kind =>
          dsimp only at one
          try simp only [bind_pure, pure_bind] at one
          obtain ⟨f, u3, hsub, one⟩ := then_ok one
          cases one
          refine ⟨fun g eq => ?_, ⟨f, rfl⟩⟩
          cases eq
          exact typ kind (by simp at small size; omega) _ _ _ hsub
        | «ArgumentEffects» given_ =>
          dsimp only at one
          try simp only [bind_pure, pure_bind] at one
          obtain ⟨f, u3, hsub, one⟩ := then_ok one
          cases one
          refine ⟨fun g eq => ?_, ⟨f, rfl⟩⟩
          cases eq
          exact eff given_ (by simp at small size; omega) _ _ _ hsub
      | «TRecord» fields =>
        dsimp only at run
        try simp only [bind_pure, pure_bind] at run
        obtain ⟨fields', u2, hmap, run⟩ := then_ok run
        cases run
        obtain ⟨long, each⟩ := map_ok _ _ _ _ _ hmap
        refine right_record _ _ _ long (fun i a b ha hb => ?_)
        obtain ⟨s1, s2, one⟩ := each i a b ha hb
        have small := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
        unfold «types».«substituteField» at one
        obtain ⟨name, kind⟩ := a
        dsimp only at one
        try simp only [bind_pure, pure_bind] at one
        obtain ⟨f, u3, hsub, one⟩ := then_ok one
        cases one
        exact ⟨rfl, typ kind (by simp at small size; omega) _ _ _ hsub⟩
      | «TFun» params result used =>
        dsimp only at run
        try simp only [bind_pure, pure_bind] at run
        obtain ⟨params', u2, hmap, run⟩ := then_ok run
        obtain ⟨result', u3, hres, run⟩ := then_ok run
        obtain ⟨used', u4, huse, run⟩ := then_ok run
        cases run
        obtain ⟨long, each⟩ := map_ok _ _ _ _ _ hmap
        refine right_fun _ _ _ _ _ _ _ long (fun i a b ha hb => ?_)
          (typ result (by simp at size; omega) _ _ _ hres) (eff used (by simp at size; omega) _ _ _ huse)
        obtain ⟨s1, s2, one⟩ := each i a b ha hb
        have small := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
        exact typ a (by simp at size; omega) _ _ _ one
    · obtain ⟨passed, held, metas, args⟩ := e
      rw [«types».«substituteEffects».eq_def] at run
      dsimp only at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨args', u2, hmap, run⟩ := then_ok run
      obtain ⟨kept, is_, mem⟩ := held_ok _ _ _ _ _ _ (lifted_ok run)
      subst is_
      obtain ⟨long, each⟩ := map_ok _ _ _ _ _ hmap
      refine right_effects _ _ _ _ _ _ _ (fun x => by simp [mem]) long (fun i a b ha hb => ?_)
      obtain ⟨s1, s2, one⟩ := each i a b ha hb
      have small := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
      unfold «types».«substituteGiven» at one
      obtain ⟨id, ts⟩ := a
      dsimp only at one
      try simp only [bind_pure, pure_bind] at one
      obtain ⟨ts', u3, hts, one⟩ := then_ok one
      cases one
      obtain ⟨len, pairs⟩ := map_ok _ _ _ _ _ hts
      refine ⟨rfl, len, fun j x y hx hy => ?_⟩
      obtain ⟨s3, s4, sub⟩ := pairs j x y hx hy
      have small' := List.sizeOf_lt_of_mem (List.mem_of_getElem? hx)
      exact typ x (by simp at small size; omega) _ _ _ sub

theorem Proof.«claims».«filledIn».holds : Claim.«claims».«filledIn».holds := by
  intro kind gv claim
  unfold «claims».«filledIn» at claim
  obtain ⟨types, htypes, claim⟩ := (bind_ok _ _ _).mp claim
  have types_is : types = gv.foldl (fun found one => found.set one.«name» one.«stands») Map.empty := by
    have : (fun (found : Map Text Ty) (one : Giv) => (pure (Map.set found one.«name» one.«stands») : M (Map Text Ty)))
        = fun found one => pure (found.set one.«name» one.«stands») := rfl
    have folded : fold (m := M) gv (Map.empty : Map Text Ty)
        (fun found one => (pure (Map.set found one.«name» one.«stands») : M (Map Text Ty)))
        = pure (gv.foldl (fun found one => found.set one.«name» one.«stands») Map.empty) := List.foldlM_pure
    rw [folded, pure_ok] at htypes
    exact htypes.symm
  have is : ∀ name, types.get name = lookG gv name := by
    intro name
    rw [types_is, types_get, Map.get_empty, Option.or_none]
  obtain ⟨_, run_body⟩ := run_handled _ _ _ claim
  obtain ⟨out, u, hsub, run_body⟩ := then_ok run_body
  have right := (filled_both _ ?_ gv types is _).1 kind rfl _ _ _ hsub
  · have := right false (lifted_ok run_body)
    cases this
  · intro at' s t v h
    cases h
    rfl
