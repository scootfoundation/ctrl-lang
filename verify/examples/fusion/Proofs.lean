import Model
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Trellis

/-!
`fused` puts a chain of list functions in one pass. The parts, in order: what the loops
of the claim's `map`, `filter` and `fold` do; what each call works out; each rewrite;
and `sound`, which follows `fused` through itself to say one of them is all it did.
-/

abbrev TE := «typed».«TExpr»
abbrev Value := «claims».«Value»
abbrev Meaning := «record add call other truth zero» (Value → Value → M (Option Value))
  (Value → List Value → M (Option Value)) (TE → M (Option Value)) (Value → M (Option Bool)) Value
abbrev S := Unit × Unit
abbrev X := Empty ⊕ Empty
abbrev C (α : Type) := Trellis.E S X α

/-! Steps of a run. -/

theorem run_bind {α β : Type} (x : C α) (f : α → C β) (s u : S) (b : β) (h : (x >>= f) s = some (.ok b, u)) :
    ∃ a t, x s = some (.ok a, t) ∧ f a t = some (.ok b, u) := by
  rw [bind_run] at h
  cases e : x s with
  | none => rw [e] at h; cases h
  | some q =>
    obtain ⟨r, t⟩ := q
    rw [e] at h
    cases r with
    | ok a => exact ⟨a, t, rfl, h⟩
    | error why => cases h

theorem index_ok {α : Type} (list : List α) (at' : Int) (v : α) (h : Trellis.index list at' = some (.ok v)) :
    0 ≤ at' ∧ list[at'.toNat]? = some v := by
  unfold Trellis.index at h
  split at h
  · exact absurd h nofun
  · split at h
    · rw [pure_ok] at h; subst h; exact ⟨by omega, ‹_›⟩
    · exact absurd h nofun

theorem index_of {α : Type} (list : List α) (n : Nat) (v : α) (h : list[n]? = some v) :
    Trellis.index list (n : Int) = some (.ok v) := by
  unfold Trellis.index
  have : ¬ (n : Int) < 0 := by omega
  simp [this, h]
  rfl

theorem add_ok (a b v : Int) (h : Trellis.add a b = some (.ok v)) : v = a + b :=
  ((checked_eq_ok _ _).mp h).2.symm

/-! One loop over a list, and the two in turn. -/

/-- One turn of `foldFrom`, where it has not come to the end. -/
theorem foldFrom_step (m : Meaning) (items : List Value) (n : Nat) (v : Value) (there : items[n]? = some v)
    (sofar step r : Value) :
    «claims».«foldFrom» m items n sofar step = some (.ok (some r)) ↔
      ∃ next, «claims».«apply» m step [sofar, v] = some (.ok (some next)) ∧
        ∃ at', Trellis.add (n : Int) 1 = some (.ok at') ∧
          «claims».«foldFrom» m items at' next step = some (.ok (some r)) := by
  have small : ¬ (n : Int) ≥ Trellis.length items := by
    have := (List.getElem?_eq_some_iff.mp there).1
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
  rw [«claims».«foldFrom».eq_def]
  simp only [small, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure, index_of _ _ _ there,
    ok_bind, List.singleton_append]
  rw [bind_ok]
  constructor
  · rintro ⟨o, ho, h⟩
    cases o with
    | none => simp [pure_ok] at h
    | some next =>
      obtain ⟨at', ha, h⟩ := (bind_ok _ _ _).mp h
      exact ⟨next, ho, at', ha, h⟩
  · rintro ⟨next, hn, at', ha, h⟩
    exact ⟨some next, hn, (bind_ok _ _ _).mpr ⟨at', ha, h⟩⟩

theorem foldFrom_end (m : Meaning) (items : List Value) (n : Nat) (done : items.length ≤ n) (sofar step : Value) :
    «claims».«foldFrom» m items n sofar step = pure (some sofar) := by
  have big : (n : Int) ≥ Trellis.length items := by
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
  rw [«claims».«foldFrom».eq_def]
  simp [big]

/-- One turn of `mapFrom` that gave a list. -/
theorem mapFrom_step (m : Meaning) (items : List Value) (n : Nat) (small : n < items.length)
    (f : Value) (done made : List Value)
    (h : «claims».«mapFrom» m items n f done = some (.ok (some made))) :
    ∃ v w at', items[n]? = some v ∧ «claims».«apply» m f [v] = some (.ok (some w)) ∧
      Trellis.add (n : Int) 1 = some (.ok at') ∧ at' = ((n + 1 : Nat) : Int) ∧
      «claims».«mapFrom» m items at' f (done ++ [w]) = some (.ok (some made)) := by
  have low : ¬ (n : Int) ≥ Trellis.length items := by
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
  have there : items[n]? = some items[n] := List.getElem?_eq_getElem small
  rw [«claims».«mapFrom».eq_def] at h
  simp only [low, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure, index_of _ _ _ there,
    ok_bind] at h
  obtain ⟨o, ho, h⟩ := (bind_ok _ _ _).mp h
  cases o with
  | none => simp [pure_ok] at h
  | some w =>
    obtain ⟨at', ha, h⟩ := (bind_ok _ _ _).mp h
    exact ⟨_, w, at', there, ho, ha, by have := add_ok _ _ _ ha; omega, h⟩

theorem mapFrom_end (m : Meaning) (items : List Value) (n : Nat) (all : items.length ≤ n)
    (f : Value) (done : List Value) : «claims».«mapFrom» m items n f done = pure (some done) := by
  have big : (n : Int) ≥ Trellis.length items := by
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
  rw [«claims».«mapFrom».eq_def]
  simp [big]

theorem mapFrom_prefix (m : Meaning) (items : List Value) (f : Value) (n : Nat) (done made : List Value)
    (h : «claims».«mapFrom» m items n f done = some (.ok (some made))) : done <+: made := by
  induction k : items.length - n generalizing n done with
  | zero =>
    rw [mapFrom_end m items n (by omega), pure_ok] at h
    cases h
    exact List.prefix_refl _
  | succ k ih =>
    obtain ⟨v, w, at', _, _, _, is, rest⟩ := mapFrom_step m items n (by omega) f done made h
    subst is
    exact (List.prefix_append _ _).trans (ih _ _ rest (by omega))

theorem apply_mapped (m : Meaning) (f step sofar v w : Value) (r : M (Option Value))
    (hf : «claims».«apply» m f [v] = some (.ok (some w))) (hs : «claims».«apply» m step [sofar, w] = r) :
    «claims».«apply» m (.«Mapped» f step) [sofar, v] = r := by
  rw [«claims».«apply».eq_def]
  have one : Trellis.index [sofar, v] 1 = some (.ok v) := index_of _ 1 _ rfl
  have zero : Trellis.index [sofar, v] 0 = some (.ok sofar) := index_of _ 0 _ rfl
  simp [Trellis.length, one, zero, ok_bind, hf, hs]

theorem apply_composed (m : Meaning) (f g v w : Value) (r : M (Option Value))
    (hf : «claims».«apply» m f [v] = some (.ok (some w))) (hg : «claims».«apply» m g [w] = r) :
    «claims».«apply» m (.«Composed» f g) [v] = r := by
  rw [«claims».«apply».eq_def]
  simp [Trellis.length, ok_bind, hf, hg]

/-- Folding what `map` gave is folding with the two in one. -/
theorem fold_map (m : Meaning) (items made : List Value) (g step r : Value) (n : Nat) (done : List Value)
    (long : done.length = n) (inside : n ≤ items.length)
    (hm : «claims».«mapFrom» m items n g done = some (.ok (some made))) (sofar : Value)
    (hf : «claims».«foldFrom» m made n sofar step = some (.ok (some r))) :
    «claims».«foldFrom» m items n sofar (.«Mapped» g step) = some (.ok (some r)) := by
  induction k : items.length - n generalizing n done sofar with
  | zero =>
    rw [mapFrom_end m items n (by omega), pure_ok] at hm
    cases hm
    rw [foldFrom_end m _ n (by omega)] at hf
    rw [foldFrom_end m items n (by omega)]
    exact hf
  | succ k ih =>
    obtain ⟨v, w, at', there, hw, ha, next_is, rest⟩ := mapFrom_step m items n (by omega) g done made hm
    subst next_is
    have got : made[n]? = some w := by
      obtain ⟨more, is⟩ := mapFrom_prefix m items g _ _ _ rest
      rw [← is, List.getElem?_append_left (by simp [long])]
      simp [← long]
    obtain ⟨next, hn, at'', ha', hf⟩ := (foldFrom_step m made n w got _ _ _).mp hf
    rw [ha] at ha'
    cases ha'
    refine (foldFrom_step m items n v there _ _ _).mpr ⟨next, apply_mapped m g step sofar v w _ hw hn, _, ha, ?_⟩
    exact ih (n + 1) (done ++ [w]) (by simp [long]) (by omega) rest next hf (by omega)

/-- Mapping what `map` gave is mapping with the two in one. -/
theorem map_map (m : Meaning) (items made out : List Value) (g f : Value) (n : Nat) (done sofar : List Value)
    (long : done.length = n) (same : sofar.length = n) (inside : n ≤ items.length)
    (hm : «claims».«mapFrom» m items n g done = some (.ok (some made)))
    (hf : «claims».«mapFrom» m made n f sofar = some (.ok (some out))) :
    «claims».«mapFrom» m items n (.«Composed» g f) sofar = some (.ok (some out)) := by
  induction k : items.length - n generalizing n done sofar with
  | zero =>
    rw [mapFrom_end m items n (by omega), pure_ok] at hm
    cases hm
    rw [mapFrom_end m _ n (by omega)] at hf
    rw [mapFrom_end m items n (by omega)]
    exact hf
  | succ k ih =>
    obtain ⟨v, w, at', there, hw, ha, next_is, rest⟩ := mapFrom_step m items n (by omega) g done made hm
    subst next_is
    obtain ⟨more, is⟩ := mapFrom_prefix m items g _ _ _ rest
    have got : made[n]? = some w := by
      rw [← is, List.getElem?_append_left (by simp [long])]
      simp [← long]
    have shorter : n < made.length := (List.getElem?_eq_some_iff.mp got).1
    obtain ⟨w', u, at'', there', hu, ha', _, hf⟩ := mapFrom_step m made n shorter f sofar out hf
    rw [got] at there'
    cases there'
    rw [ha] at ha'
    cases ha'
    have low : ¬ (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have step : «claims».«mapFrom» m items ((n + 1 : Nat) : Int) (.«Composed» g f) (sofar ++ [u]) =
        some (.ok (some out)) := by
      exact ih (n + 1) (done ++ [w]) (sofar ++ [u]) (by simp [long]) (by simp [same]) (by omega) rest hf
        (by omega)
    rw [«claims».«mapFrom».eq_def]
    simp only [low, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure, index_of _ _ _ there,
      ok_bind]
    rw [bind_ok]
    exact ⟨some u, apply_composed m g f v w _ hw hu, (bind_ok _ _ _).mpr ⟨_, ha, step⟩⟩

theorem filterFrom_end (m : Meaning) (items : List Value) (n : Nat) (all : items.length ≤ n)
    (f : Value) (done : List Value) : «claims».«filterFrom» m items n f done = pure (some done) := by
  have big : (n : Int) ≥ Trellis.length items := by
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
  rw [«claims».«filterFrom».eq_def]
  simp [big]

theorem filterFrom_step (m : Meaning) (items : List Value) (n : Nat) (small : n < items.length)
    (f : Value) (done made : List Value)
    (h : «claims».«filterFrom» m items n f done = some (.ok (some made))) :
    ∃ v kept held, items[n]? = some v ∧ «claims».«apply» m f [v] = some (.ok (some kept)) ∧
      m.«truth» kept = some (.ok (some held)) ∧ Trellis.add (n : Int) 1 = some (.ok ((n + 1 : Nat) : Int)) ∧
      «claims».«filterFrom» m items ((n + 1 : Nat) : Int) f (if held then done ++ [v] else done) =
        some (.ok (some made)) := by
  have low : ¬ (n : Int) ≥ Trellis.length items := by
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
  have there : items[n]? = some items[n] := List.getElem?_eq_getElem small
  rw [«claims».«filterFrom».eq_def] at h
  simp only [low, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure, index_of _ _ _ there,
    ok_bind] at h
  obtain ⟨o, ho, h⟩ := (bind_ok _ _ _).mp h
  cases o with
  | none => simp [pure_ok] at h
  | some kept =>
    obtain ⟨t, ht, h⟩ := (bind_ok _ _ _).mp h
    cases t with
    | none => simp [pure_ok] at h
    | some held =>
      obtain ⟨at', ha, h⟩ := (bind_ok _ _ _).mp h
      have : at' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ ha; omega
      subst this
      refine ⟨_, kept, held, there, ho, ht, ha, ?_⟩
      cases held <;> simpa using h

theorem filterFrom_prefix (m : Meaning) (items : List Value) (f : Value) (n : Nat) (done made : List Value)
    (h : «claims».«filterFrom» m items n f done = some (.ok (some made))) : done <+: made := by
  induction k : items.length - n generalizing n done with
  | zero =>
    rw [filterFrom_end m items n (by omega), pure_ok] at h
    cases h
    exact List.prefix_refl _
  | succ k ih =>
    obtain ⟨v, kept, held, _, _, _, _, rest⟩ := filterFrom_step m items n (by omega) f done made h
    have := ih _ _ rest (by omega)
    cases held
    · exact this
    · exact (List.prefix_append _ _).trans this

theorem apply_filtered (m : Meaning) (keep step sofar v kept : Value) (held : Bool) (r : M (Option Value))
    (hk : «claims».«apply» m keep [v] = some (.ok (some kept)))
    (ht : m.«truth» kept = some (.ok (some held)))
    (hs : (if held then «claims».«apply» m step [sofar, v] else pure (some sofar)) = r) :
    «claims».«apply» m (.«Filtered» keep step) [sofar, v] = r := by
  rw [«claims».«apply».eq_def]
  have one : Trellis.index [sofar, v] 1 = some (.ok v) := index_of _ 1 _ rfl
  have zero : Trellis.index [sofar, v] 0 = some (.ok sofar) := index_of _ 0 _ rfl
  subst hs
  cases held <;> simp [Trellis.length, one, zero, ok_bind, hk, ht] <;> rfl

/-- Folding what `filter` gave is folding with the two in one. -/
theorem fold_filter (m : Meaning) (items made : List Value) (keep step r : Value) (n : Nat) (done : List Value)
    (inside : n ≤ items.length)
    (hm : «claims».«filterFrom» m items n keep done = some (.ok (some made))) (sofar : Value)
    (hf : «claims».«foldFrom» m made done.length sofar step = some (.ok (some r))) :
    «claims».«foldFrom» m items n sofar (.«Filtered» keep step) = some (.ok (some r)) := by
  induction k : items.length - n generalizing n done sofar with
  | zero =>
    rw [filterFrom_end m items n (by omega), pure_ok] at hm
    cases hm
    rw [foldFrom_end m _ _ (Nat.le_refl _)] at hf
    rw [foldFrom_end m items n (by omega)]
    exact hf
  | succ k ih =>
    obtain ⟨v, kept, held, there, hk, ht, ha, rest⟩ := filterFrom_step m items n (by omega) keep done made hm
    refine (foldFrom_step m items n v there _ _ _).mpr ?_
    cases held with
    | false =>
      refine ⟨sofar, apply_filtered m keep step sofar v kept false _ hk ht rfl, _, ha, ?_⟩
      exact ih (n + 1) done (by omega) rest sofar hf (by omega)
    | true =>
      have got : made[done.length]? = some v := by
        obtain ⟨more, is⟩ := filterFrom_prefix m items keep _ _ _ rest
        simp only [if_true] at is
        rw [← is, List.getElem?_append_left (by simp)]
        simp
      obtain ⟨next, hn, at', ha', hf⟩ := (foldFrom_step m made done.length v got _ _ _).mp hf
      have : at' = (((done ++ [v]).length : Nat) : Int) := by
        have := add_ok _ _ _ ha'
        simp
        omega
      subst this
      refine ⟨next, apply_filtered m keep step sofar v kept true _ hk ht hn, _, ha, ?_⟩
      exact ih (n + 1) (done ++ [v]) (by omega) rest next hf (by omega)

/-! What the list functions work out. -/

abbrev val (m : Meaning) (e : TE) := «claims».«valueOf» m e

/-- A call of a function, with these arguments. -/
abbrev call (line : Int) (kind : «shapes».«Type») (id : Text) (types : List «shapes».«Type») (args : List TE)
    (effects : «shapes».«Effects») : TE :=
  .«TExpr» line kind none (.«TDirect» id types args [] effects)

theorem folded_says (m : Meaning) (x y z : Option Value) (r : Value) :
    «claims».«folded» m x y z = some (.ok (some r)) ↔
      ∃ items first f, x = some (.«Items» items) ∧ y = some first ∧ z = some f ∧
        «claims».«foldFrom» m items 0 first f = some (.ok (some r)) := by
  rw [«claims».«folded».eq_def]
  cases x with
  | none => simp [pure_ok]
  | some x =>
    cases x with
    | «Items» items =>
      cases y with
      | none => simp [pure_ok]
      | some first =>
        cases z with
        | none => simp [pure_ok]
        | some f => simp
    | _ => simp [pure_ok]

theorem mapped_says (m : Meaning) (x f : Option Value) (r : Value) :
    «claims».«mapped» m x f = some (.ok (some r)) ↔
      ∃ items g made, x = some (.«Items» items) ∧ f = some g ∧
        «claims».«mapFrom» m items 0 g [] = some (.ok (some made)) ∧ r = .«Items» made := by
  rw [«claims».«mapped».eq_def]
  cases x with
  | none => simp [pure_ok]
  | some x =>
    cases x with
    | «Items» items =>
      cases f with
      | none => simp [pure_ok]
      | some g =>
        dsimp only
        try simp only [bind_pure, pure_bind]
        rw [bind_ok]
        constructor
        · rintro ⟨o, ho, h⟩
          cases o with
          | none => simp [pure_ok] at h
          | some made =>
            rw [pure_ok] at h
            cases h
            exact ⟨items, g, made, rfl, rfl, ho, rfl⟩
        · rintro ⟨_, _, made, rfl', rfl'', ho, rfl⟩
          cases rfl'
          cases rfl''
          exact ⟨some made, ho, rfl⟩
    | _ => simp [pure_ok]

theorem filtered_says (m : Meaning) (x f : Option Value) (r : Value) :
    «claims».«filtered» m x f = some (.ok (some r)) ↔
      ∃ items g made, x = some (.«Items» items) ∧ f = some g ∧
        «claims».«filterFrom» m items 0 g [] = some (.ok (some made)) ∧ r = .«Items» made := by
  rw [«claims».«filtered».eq_def]
  cases x with
  | none => simp [pure_ok]
  | some x =>
    cases x with
    | «Items» items =>
      cases f with
      | none => simp [pure_ok]
      | some g =>
        dsimp only
        try simp only [bind_pure, pure_bind]
        rw [bind_ok]
        constructor
        · rintro ⟨o, ho, h⟩
          cases o with
          | none => simp [pure_ok] at h
          | some made =>
            rw [pure_ok] at h
            cases h
            exact ⟨items, g, made, rfl, rfl, ho, rfl⟩
        · rintro ⟨_, _, made, rfl', rfl'', ho, rfl⟩
          cases rfl'
          cases rfl''
          exact ⟨some made, ho, rfl⟩
    | _ => simp [pure_ok]

theorem gives_fold (m : Meaning) (line : Int) (kind : «shapes».«Type») (coercion : Option «typed».«Coercion»)
    (types : List «shapes».«Type») (args : List TE) (passed : List Text) (effects : «shapes».«Effects»)
    (r : Value) :
    val m (.«TExpr» line kind coercion (.«TDirect» (text "standard/list.fold") types args passed effects)) =
        some (.ok (some r)) ↔
      ∃ a b c items first f, args = [a, b, c] ∧ val m a = some (.ok (some (.«Items» items))) ∧
        val m b = some (.ok (some first)) ∧ val m c = some (.ok (some f)) ∧
        «claims».«foldFrom» m items 0 first f = some (.ok (some r)) := by
  unfold val
  rw [«claims».«valueOf».eq_def]
  dsimp only
  simp only [beq_self_eq_true, if_true, bind_pure, pure_bind]
  match args with
  | [a, b, c] =>
    have h0 : Trellis.index [a, b, c] 0 = some (.ok a) := index_of _ 0 _ rfl
    have h1 : Trellis.index [a, b, c] 1 = some (.ok b) := index_of _ 1 _ rfl
    have h2 : Trellis.index [a, b, c] 2 = some (.ok c) := index_of _ 2 _ rfl
    have three : (Trellis.length [a, b, c] != 3) = false := rfl
    simp only [three, Bool.false_eq_true, if_false, h0, h1, h2, ok_bind]
    constructor
    · intro h
      obtain ⟨x, hx, h⟩ := (bind_ok _ _ _).mp h
      obtain ⟨y, hy, h⟩ := (bind_ok _ _ _).mp h
      obtain ⟨z, hz, h⟩ := (bind_ok _ _ _).mp h
      obtain ⟨items, first, f, rfl, rfl, rfl, h⟩ := (folded_says _ _ _ _ _).mp h
      exact ⟨a, b, c, items, first, f, rfl, hx, hy, hz, h⟩
    · rintro ⟨_, _, _, items, first, f, is, hx, hy, hz, h⟩
      cases is
      exact (bind_ok _ _ _).mpr ⟨_, hx, (bind_ok _ _ _).mpr ⟨_, hy, (bind_ok _ _ _).mpr
        ⟨_, hz, (folded_says _ _ _ _ _).mpr ⟨items, first, f, rfl, rfl, rfl, h⟩⟩⟩⟩
  | [] => simp [Trellis.length, pure_ok]
  | [_] => simp [Trellis.length, pure_ok]
  | [_, _] => simp [Trellis.length, pure_ok]
  | a :: b :: c :: d :: rest =>
    have other : (Trellis.length (a :: b :: c :: d :: rest) != 3) = true := by
      unfold Trellis.length; simp; omega
    simp [other, pure_ok]

theorem map_id (id : Text) (is : id = text "standard/list.map" ∨ id = text "standard/spread.spreadMap") :
    (id == text "standard/list.fold") = false ∧
      ∀ {α : Type} (a b : α), (if (id == text "standard/list.map") = true then a
        else if (id == text "standard/spread.spreadMap") = true then a else b) = a := by
  have other : (text "standard/spread.spreadMap" == text "standard/list.map") = false := by decide +kernel
  have f1 : (text "standard/list.map" == text "standard/list.fold") = false := by decide +kernel
  have f2 : (text "standard/spread.spreadMap" == text "standard/list.fold") = false := by decide +kernel
  rcases is with rfl | rfl
  · exact ⟨f1, fun a b => by simp⟩
  · exact ⟨f2, fun a b => by simp [other]⟩

theorem gives_map (m : Meaning) (line : Int) (kind : «shapes».«Type») (coercion : Option «typed».«Coercion»)
    (id : Text) (is : id = text "standard/list.map" ∨ id = text "standard/spread.spreadMap")
    (types : List «shapes».«Type») (args : List TE) (passed : List Text) (effects : «shapes».«Effects»)
    (r : Value) :
    val m (.«TExpr» line kind coercion (.«TDirect» id types args passed effects)) = some (.ok (some r)) ↔
      ∃ a b items g made, args = [a, b] ∧ val m a = some (.ok (some (.«Items» items))) ∧
        val m b = some (.ok (some g)) ∧ «claims».«mapFrom» m items 0 g [] = some (.ok (some made)) ∧
        r = .«Items» made := by
  unfold val
  rw [«claims».«valueOf».eq_def]
  dsimp only
  simp only [(map_id id is).1, (map_id id is).2, Bool.false_eq_true, if_false, if_true, bind_pure, pure_bind]
  match args with
  | [a, b] =>
    have h0 : Trellis.index [a, b] 0 = some (.ok a) := index_of _ 0 _ rfl
    have h1 : Trellis.index [a, b] 1 = some (.ok b) := index_of _ 1 _ rfl
    have two : (Trellis.length [a, b] != 2) = false := rfl
    simp only [two, Bool.false_eq_true, if_false, h0, h1, ok_bind]
    constructor
    · intro h
      obtain ⟨x, hx, h⟩ := (bind_ok _ _ _).mp h
      obtain ⟨y, hy, h⟩ := (bind_ok _ _ _).mp h
      obtain ⟨items, g, made, rfl, rfl, loop, rfl⟩ := (mapped_says _ _ _ _).mp h
      exact ⟨a, b, items, g, made, rfl, hx, hy, loop, rfl⟩
    · rintro ⟨_, _, items, g, made, is, hx, hy, h, rfl⟩
      cases is
      exact (bind_ok _ _ _).mpr ⟨_, hx, (bind_ok _ _ _).mpr ⟨_, hy,
        (mapped_says _ _ _ _).mpr ⟨items, g, made, rfl, rfl, h, rfl⟩⟩⟩
  | [] => simp [Trellis.length, pure_ok]
  | [_] => simp [Trellis.length, pure_ok]
  | a :: b :: c :: rest =>
    have other : (Trellis.length (a :: b :: c :: rest) != 2) = true := by
      unfold Trellis.length; simp; omega
    simp [other, pure_ok]

theorem gives_filter (m : Meaning) (line : Int) (kind : «shapes».«Type») (coercion : Option «typed».«Coercion»)
    (types : List «shapes».«Type») (args : List TE) (passed : List Text) (effects : «shapes».«Effects»)
    (r : Value) :
    val m (.«TExpr» line kind coercion (.«TDirect» (text "standard/list.filter") types args passed effects)) =
        some (.ok (some r)) ↔
      ∃ a b items g made, args = [a, b] ∧ val m a = some (.ok (some (.«Items» items))) ∧
        val m b = some (.ok (some g)) ∧ «claims».«filterFrom» m items 0 g [] = some (.ok (some made)) ∧
        r = .«Items» made := by
  unfold val
  rw [«claims».«valueOf».eq_def]
  dsimp only
  have n_fold : (text "standard/list.filter" == text "standard/list.fold") = false := by decide +kernel
  have n_map : (text "standard/list.filter" == text "standard/list.map") = false := by decide +kernel
  have n_spread : (text "standard/list.filter" == text "standard/spread.spreadMap") = false := by decide +kernel
  simp only [n_fold, n_map, n_spread, beq_self_eq_true, Bool.false_eq_true, if_false, if_true, bind_pure, pure_bind]
  match args with
  | [a, b] =>
    have h0 : Trellis.index [a, b] 0 = some (.ok a) := index_of _ 0 _ rfl
    have h1 : Trellis.index [a, b] 1 = some (.ok b) := index_of _ 1 _ rfl
    have two : (Trellis.length [a, b] != 2) = false := rfl
    simp only [two, Bool.false_eq_true, if_false, h0, h1, ok_bind]
    constructor
    · intro h
      obtain ⟨x, hx, h⟩ := (bind_ok _ _ _).mp h
      obtain ⟨y, hy, h⟩ := (bind_ok _ _ _).mp h
      obtain ⟨items, g, made, rfl, rfl, loop, rfl⟩ := (filtered_says _ _ _ _).mp h
      exact ⟨a, b, items, g, made, rfl, hx, hy, loop, rfl⟩
    · rintro ⟨_, _, items, g, made, is, hx, hy, h, rfl⟩
      cases is
      exact (bind_ok _ _ _).mpr ⟨_, hx, (bind_ok _ _ _).mpr ⟨_, hy,
        (filtered_says _ _ _ _).mpr ⟨items, g, made, rfl, rfl, h, rfl⟩⟩⟩
  | [] => simp [Trellis.length, pure_ok]
  | [_] => simp [Trellis.length, pure_ok]
  | a :: b :: c :: rest =>
    have other : (Trellis.length (a :: b :: c :: rest) != 2) = true := by
      unfold Trellis.length; simp; omega
    simp [other, pure_ok]

/-- A function `fused` writes is the two it is made from. -/
theorem writes_mapped (m : Meaning) (line : Int) (kind : «shapes».«Type») (types : List «shapes».«Type»)
    (a b : TE) (passed : List Text) (effects : «shapes».«Effects») (x y : Value)
    (hx : val m a = some (.ok (some x))) (hy : val m b = some (.ok (some y))) :
    val m (.«TExpr» line kind none (.«TDirect» (text "standard/list.mapped") types [a, b] passed effects)) =
      some (.ok (some (.«Mapped» x y))) := by
  unfold val at *
  rw [«claims».«valueOf».eq_def]
  dsimp only
  have n_fold : (text "standard/list.mapped" == text "standard/list.fold") = false := by decide +kernel
  have n_map : (text "standard/list.mapped" == text "standard/list.map") = false := by decide +kernel
  have n_spread : (text "standard/list.mapped" == text "standard/spread.spreadMap") = false := by decide +kernel
  have n_filter : (text "standard/list.mapped" == text "standard/list.filter") = false := by decide +kernel
  have h0 : Trellis.index [a, b] 0 = some (.ok a) := index_of _ 0 _ rfl
  have h1 : Trellis.index [a, b] 1 = some (.ok b) := index_of _ 1 _ rfl
  have two : (Trellis.length [a, b] != 2) = false := rfl
  simp only [n_fold, n_map, n_spread, n_filter, beq_self_eq_true, two, Bool.false_eq_true, if_false, if_true, bind_pure,
    pure_bind, h0, h1, ok_bind, hx, hy]
  rw [«claims».«pair».eq_def]
  rfl

/-- A function `fused` writes is the two it is made from. -/
theorem writes_filtered (m : Meaning) (line : Int) (kind : «shapes».«Type») (types : List «shapes».«Type»)
    (a b : TE) (passed : List Text) (effects : «shapes».«Effects») (x y : Value)
    (hx : val m a = some (.ok (some x))) (hy : val m b = some (.ok (some y))) :
    val m (.«TExpr» line kind none (.«TDirect» (text "standard/list.filtered") types [a, b] passed effects)) =
      some (.ok (some (.«Filtered» x y))) := by
  unfold val at *
  rw [«claims».«valueOf».eq_def]
  dsimp only
  have n_fold : (text "standard/list.filtered" == text "standard/list.fold") = false := by decide +kernel
  have n_map : (text "standard/list.filtered" == text "standard/list.map") = false := by decide +kernel
  have n_spread : (text "standard/list.filtered" == text "standard/spread.spreadMap") = false := by decide +kernel
  have n_filter : (text "standard/list.filtered" == text "standard/list.filter") = false := by decide +kernel
  have n_mapped : (text "standard/list.filtered" == text "standard/list.mapped") = false := by decide +kernel
  have h0 : Trellis.index [a, b] 0 = some (.ok a) := index_of _ 0 _ rfl
  have h1 : Trellis.index [a, b] 1 = some (.ok b) := index_of _ 1 _ rfl
  have two : (Trellis.length [a, b] != 2) = false := rfl
  simp only [n_fold, n_map, n_spread, n_filter, n_mapped, beq_self_eq_true, two, Bool.false_eq_true, if_false, if_true, bind_pure,
    pure_bind, h0, h1, ok_bind, hx, hy]
  rw [«claims».«pair».eq_def]
  rfl

/-- A function `fused` writes is the two it is made from. -/
theorem writes_composed (m : Meaning) (line : Int) (kind : «shapes».«Type») (types : List «shapes».«Type»)
    (a b : TE) (passed : List Text) (effects : «shapes».«Effects») (x y : Value)
    (hx : val m a = some (.ok (some x))) (hy : val m b = some (.ok (some y))) :
    val m (.«TExpr» line kind none (.«TDirect» (text "standard/list.composed") types [a, b] passed effects)) =
      some (.ok (some (.«Composed» x y))) := by
  unfold val at *
  rw [«claims».«valueOf».eq_def]
  dsimp only
  have n_fold : (text "standard/list.composed" == text "standard/list.fold") = false := by decide +kernel
  have n_map : (text "standard/list.composed" == text "standard/list.map") = false := by decide +kernel
  have n_spread : (text "standard/list.composed" == text "standard/spread.spreadMap") = false := by decide +kernel
  have n_filter : (text "standard/list.composed" == text "standard/list.filter") = false := by decide +kernel
  have n_mapped : (text "standard/list.composed" == text "standard/list.mapped") = false := by decide +kernel
  have n_filtered : (text "standard/list.composed" == text "standard/list.filtered") = false := by decide +kernel
  have h0 : Trellis.index [a, b] 0 = some (.ok a) := index_of _ 0 _ rfl
  have h1 : Trellis.index [a, b] 1 = some (.ok b) := index_of _ 1 _ rfl
  have two : (Trellis.length [a, b] != 2) = false := rfl
  simp only [n_fold, n_map, n_spread, n_filter, n_mapped, n_filtered, beq_self_eq_true, two, Bool.false_eq_true, if_false, if_true, bind_pure,
    pure_bind, h0, h1, ok_bind, hx, hy]
  rw [«claims».«pair».eq_def]
  rfl

theorem called (wanted : Text) (e : TE) (inner : «record args typeArgs» (List TE) (List «shapes».«Type»))
    (h : «inline».«callTo» wanted e = some (.ok (some inner))) :
    ∃ line kind id types effects, e = .«TExpr» line kind none (.«TDirect» id types inner.«args» [] effects) ∧
      (id = wanted ∨ (wanted = text "standard/list.map" ∧ id = text "standard/spread.spreadMap")) := by
  obtain ⟨line, kind, coercion, node⟩ := e
  rw [«inline».«callTo».eq_def] at h
  cases coercion with
  | some c => simp [pure_ok] at h
  | none =>
    cases node
    case TDirect id types args passed effects =>
      simp [bind_ok, pure_ok, «inline».«spreading»] at h
      have none_ : ∀ n : List Text, Trellis.length n = 0 → n = [] := by
        intro n h
        cases n with
        | nil => rfl
        | cons a b =>
          unfold Trellis.length at h
          simp only [List.length_cons, Int.ofNat_eq_natCast] at h
          omega
      by_cases same : id = wanted
      · rw [if_pos same] at h
        by_cases empty : Trellis.length passed = 0
        · rw [if_pos empty, pure_ok] at h
          cases h
          cases none_ _ empty
          exact ⟨line, kind, id, types, effects, rfl, .inl same⟩
        · rw [if_neg empty] at h
          simp [pure_ok] at h
      · rw [if_neg same] at h
        by_cases map : wanted = text "standard/list.map"
        · rw [if_pos map] at h
          by_cases spread : id = text "standard/spread.spreadMap"
          · rw [if_pos spread] at h
            by_cases empty : Trellis.length passed = 0
            · rw [if_pos empty, pure_ok] at h
              cases h
              cases none_ _ empty
              exact ⟨line, kind, id, types, effects, rfl, .inr ⟨map, spread⟩⟩
            · rw [if_neg empty] at h
              simp [pure_ok] at h
          · rw [if_neg spread] at h
            simp [pure_ok] at h
        · rw [if_neg map] at h
          simp [pure_ok] at h
    all_goals simp [pure_ok] at h

/-! The values of what the other rewrite writes. -/

theorem gives_sum (m : Meaning) (line : Int) (kind : «shapes».«Type») (coercion : Option «typed».«Coercion»)
    (args : List TE) (about : «shapes».«Type») (r : Value) :
    val m (.«TExpr» line kind coercion (.«TBuiltin» (text "sum") args about)) = some (.ok (some r)) →
      ∃ a items, args = [a] ∧ val m a = some (.ok (some (.«Items» items))) ∧
        «claims».«foldFrom» m items 0 m.«zero» .«Adding» = some (.ok (some r)) := by
  unfold val
  rw [«claims».«valueOf».eq_def]
  dsimp only
  intro h
  match args with
  | [a] =>
    have h0 : Trellis.index [a] 0 = some (.ok a) := index_of _ 0 _ rfl
    have one : (Trellis.length [a] != 1) = false := rfl
    have n : (text "sum" != text "sum") = false := by simp
    simp only [n, one, Bool.false_eq_true, if_false, bind_pure, pure_bind, h0, ok_bind] at h
    obtain ⟨x, hx, h⟩ := (bind_ok _ _ _).mp h
    cases x with
    | none => simp [pure_ok] at h
    | some x =>
      cases x with
      | «Items» items => exact ⟨a, items, rfl, hx, h⟩
      | _ => simp [pure_ok] at h
  | [] => simp [Trellis.length, pure_ok] at h
  | a :: b :: rest =>
    have other : (Trellis.length (a :: b :: rest) != 1) = true := by
      unfold Trellis.length; simp; omega
    simp [other, pure_ok] at h

/-! What one run of `fused` can have done. -/

theorem pure_eq {α : Type} {a b : α} {s t : S} : (pure a : C α) s = some (.ok b, t) → a = b := by
  intro h
  rw [pure_run] at h
  cases h
  rfl

theorem lift_eq {α : Type} {x : M α} {a : α} {s t : S} : (liftM x : C α) s = some (.ok a, t) → x = some (.ok a) := by
  intro h
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r => cases r <;> cases h <;> rfl

abbrev whole (line : Int) (kind : «shapes».«Type») (node : «typed».«TNode») : TE := .«TExpr» line kind none node

/-- `made` works out what `node` did, whenever both work something out. -/
def Keeps (node made : «typed».«TNode») : Prop :=
  ∀ m line kind r, val m (whole line kind node) = some (.ok (some r)) →
    ∀ y, val m (whole line kind made) = some (.ok y) → y = some r

theorem Keeps.refl (node : «typed».«TNode») : Keeps node node := by
  intro m line kind r h y hy
  rw [h] at hy
  cases hy
  rfl

theorem Keeps.after {node next made : «typed».«TNode»}
    (same : ∀ m line kind r, val m (whole line kind node) = some (.ok (some r)) →
      val m (whole line kind next) = some (.ok (some r)))
    (rest : Keeps next made) : Keeps node made :=
  fun m line kind r h y hy => rest m line kind r (same m line kind r h) y hy

def Sound (w : «typed».«TNode» → C «typed».«TNode») : Prop :=
  ∀ node s made t, w node s = some (.ok made, t) → Keeps node made

open Lean.Order in
theorem sound_admissible : admissible (fun w : «typed».«TNode» → C «typed».«TNode» => Sound w) := by
  refine admissible_pi_apply (fun node (x : C «typed».«TNode») =>
    ∀ s made t, x s = some (.ok made, t) → Keeps node made) (fun node => ?_)
  refine admissible_pi_apply (fun (s : S) (o : Option (Except (Why X) «typed».«TNode» × S)) =>
    ∀ made t, o = some (.ok made, t) → Keeps node made) (fun s => ?_)
  refine admissible_pi _ (fun made => admissible_pi _ (fun t => ?_))
  exact Option.admissible_eq_some (Keeps node made) (Except.ok made, t)

/-- Takes a run apart into what each of its steps gave. -/
syntax "peel" ident : tactic
macro_rules
  | `(tactic| peel $run) => `(tactic| repeat' (first
      | split at $run:ident
      | (with_reducible replace $run := run_bind _ _ _ _ _ $run
         obtain ⟨_, _, e, $run:ident⟩ := $run
         try replace e := lift_eq e)))

/-! The pieces `fused` writes. -/

theorem same_index {α : Type} {l : List α} {i : Int} {a b : α} (h : Trellis.index l i = some (.ok a))
    (n : Nat) (at_ : i = (n : Int)) (there : l[n]? = some b) : a = b := by
  subst at_
  rw [index_of l n b there] at h
  cases h
  rfl

theorem step_is (helper : Text) (ta : List «shapes».«Type») (x y : TE) (sofar value : «shapes».«Type») (e : TE)
    (h : «inline».«step» helper ta [x, y] sofar value = some (.ok e)) :
    ∃ line kind effects, e = .«TExpr» line kind none (.«TDirect» helper ta [x, y] [] effects) := by
  obtain ⟨line, k, c, n⟩ := x
  have h0 : Trellis.index [«typed».«TExpr».«TExpr» line k c n, y] 0 = some (.ok (.«TExpr» line k c n)) :=
    index_of _ 0 _ rfl
  rw [«inline».«step».eq_def] at h
  simp only [h0, ok_bind] at h
  obtain ⟨_, _, h⟩ := (bind_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_ok _ _ _).mp h
  rw [pure_ok] at h
  cases h
  exact ⟨_, _, _, rfl⟩

theorem composition_is (given between gives : «shapes».«Type») (f g e : TE)
    (h : «inline».«composition» given between gives f g = some (.ok e)) :
    ∃ line kind types effects,
      e = .«TExpr» line kind none (.«TDirect» (text "standard/list.composed") types [f, g] [] effects) := by
  obtain ⟨line, k, c, n⟩ := f
  rw [«inline».«composition».eq_def] at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := (bind_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_ok _ _ _).mp h
  rw [pure_ok] at h
  cases h
  exact ⟨_, _, _, _, rfl⟩

theorem val_int (m : Meaning) (line : Int) (kind : «shapes».«Type») :
    val m (.«TExpr» line kind none (.«TInt» (text "0"))) = some (.ok (some m.«zero»)) := by
  unfold val
  rw [«claims».«valueOf».eq_def]
  simp
  rfl

theorem val_num (m : Meaning) (line : Int) (kind : «shapes».«Type») :
    val m (.«TExpr» line kind none (.«TNum» (text "0.0"))) = some (.ok (some m.«zero»)) := by
  unfold val
  rw [«claims».«valueOf».eq_def]
  simp
  rfl

theorem val_add (m : Meaning) (line : Int) (kind : «shapes».«Type») (id : Text) (types : List «shapes».«Type»)
    (is : id = text "standard/list.addInteger" ∨ id = text "standard/list.addNumber") :
    val m (.«TExpr» line kind none (.«TFunctionRef» id types)) = some (.ok (some .«Adding»)) := by
  unfold val
  rw [«claims».«valueOf».eq_def]
  have other : (text "standard/list.addNumber" == text "standard/list.addInteger") = false := by decide +kernel
  rcases is with rfl | rfl <;> simp [other] <;> rfl

theorem summed_is (h : «types».«Types».Ops S X) (inner : «record args typeArgs» (List TE) (List «shapes».«Type»))
    (list : TE) (s t : S) (made : «typed».«TNode») (run : «inline».«summed» h inner list s = some (.ok made, t)) :
    ∃ x g line zeroKind zero addKind add stepLine stepKind types outer effects stepEffects,
      Trellis.index inner.«args» 0 = some (.ok x) ∧ Trellis.index inner.«args» 1 = some (.ok g) ∧
      (zero = .«TInt» (text "0") ∨ zero = .«TNum» (text "0.0")) ∧
      (add = text "standard/list.addInteger" ∨ add = text "standard/list.addNumber") ∧
      made = .«TDirect» (text "standard/list.fold") outer
        [x, .«TExpr» line zeroKind none zero,
          .«TExpr» stepLine stepKind none (.«TDirect» (text "standard/list.mapped") types
            [g, .«TExpr» line addKind none (.«TFunctionRef» add [])] [] stepEffects)] [] effects := by
  obtain ⟨line, k, c, n⟩ := list
  rw [«inline».«summed».eq_def] at run
  simp only [pure_bind, bind_pure] at run
  peel run
  all_goals
    cases pure_eq run
    obtain ⟨_, _, _, rfl⟩ := step_is _ _ _ _ _ _ _ ‹«inline».«step» _ _ _ _ _ = some _›
    first
      | exact ⟨_, _, line, _, _, _, _, _, _, _, _, _, _, ‹Trellis.index inner.«args» 0 = _›,
          ‹Trellis.index inner.«args» 1 = _›, .inl rfl, .inl rfl, rfl⟩
      | exact ⟨_, _, line, _, _, _, _, _, _, _, _, _, _, ‹Trellis.index inner.«args» 0 = _›,
          ‹Trellis.index inner.«args» 1 = _›, .inl rfl, .inr rfl, rfl⟩
      | exact ⟨_, _, line, _, _, _, _, _, _, _, _, _, _, ‹Trellis.index inner.«args» 0 = _›,
          ‹Trellis.index inner.«args» 1 = _›, .inr rfl, .inl rfl, rfl⟩
      | exact ⟨_, _, line, _, _, _, _, _, _, _, _, _, _, ‹Trellis.index inner.«args» 0 = _›,
          ‹Trellis.index inner.«args» 1 = _›, .inr rfl, .inr rfl, rfl⟩

/-! Each rewrite writes something that works out what it replaced. -/

def Same (node next : «typed».«TNode») : Prop :=
  ∀ m line kind r, val m (whole line kind node) = some (.ok (some r)) →
    val m (whole line kind next) = some (.ok (some r))

theorem fold_over_map {id : Text} {targs targs' ta : List «shapes».«Type»} {args : List TE} {passed : List Text}
    {effects : «shapes».«Effects»} {a0 init stepF x g e : TE} {sofar value : «shapes».«Type»}
    {inner : «record args typeArgs» (List TE) (List «shapes».«Type»)}
    (hs : «inline».«step» (text "standard/list.mapped") ta [g, stepF] sofar value = some (.ok e))
    (hc : «inline».«callTo» (text "standard/list.map") a0 = some (.ok (some inner)))
    (isFold : (id == text "standard/list.fold") = true)
    (i0 : Trellis.index args 0 = some (.ok a0)) (i1 : Trellis.index args 1 = some (.ok init))
    (i2 : Trellis.index args 2 = some (.ok stepF)) (n0 : Trellis.index inner.«args» 0 = some (.ok x))
    (n1 : Trellis.index inner.«args» 1 = some (.ok g)) :
    Same (.«TDirect» id targs args passed effects) (.«TDirect» id targs' [x, init, e] passed effects) := by
  intro m line kind r hv
  cases beq_iff_eq.mp isFold
  obtain ⟨a, b, c, items, first, f, rfl, ha, hb, hf, loop⟩ := (gives_fold _ _ _ _ _ _ _ _ _).mp hv
  cases same_index (b := a) i0 0 rfl rfl
  cases same_index (b := b) i1 1 rfl rfl
  cases same_index (b := c) i2 2 rfl rfl
  obtain ⟨l, k, id', types, eff, is, which⟩ := called _ _ _ hc
  subst is
  have which' : id' = text "standard/list.map" ∨ id' = text "standard/spread.spreadMap" := by
    rcases which with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr h
  obtain ⟨a', b', its, g', made, shape, hx, hg, mapping, eq⟩ := (gives_map _ _ _ _ _ which' _ _ _ _ _).mp ha
  cases eq
  rw [shape] at n0 n1
  cases same_index (b := a') n0 0 rfl rfl
  cases same_index (b := b') n1 1 rfl rfl
  obtain ⟨_, _, _, rfl⟩ := step_is _ _ _ _ _ _ _ hs
  refine (gives_fold _ _ _ _ _ _ _ _ _).mpr ⟨_, _, _, its, first, _, rfl, hx, hb,
    writes_mapped _ _ _ _ _ _ _ _ _ _ hg hf, ?_⟩
  exact fold_map m its items g' f r 0 [] rfl (Nat.zero_le _) mapping first loop

theorem fold_over_filter {id : Text} {targs targs' ta : List «shapes».«Type»} {args : List TE}
    {passed : List Text} {effects : «shapes».«Effects»} {a0 init stepF x g e : TE} {sofar value : «shapes».«Type»}
    {inner : «record args typeArgs» (List TE) (List «shapes».«Type»)}
    (hs : «inline».«step» (text "standard/list.filtered") ta [g, stepF] sofar value = some (.ok e))
    (hc : «inline».«callTo» (text "standard/list.filter") a0 = some (.ok (some inner)))
    (isFold : (id == text "standard/list.fold") = true)
    (i0 : Trellis.index args 0 = some (.ok a0)) (i1 : Trellis.index args 1 = some (.ok init))
    (i2 : Trellis.index args 2 = some (.ok stepF)) (n0 : Trellis.index inner.«args» 0 = some (.ok x))
    (n1 : Trellis.index inner.«args» 1 = some (.ok g)) :
    Same (.«TDirect» id targs args passed effects) (.«TDirect» id targs' [x, init, e] passed effects) := by
  intro m line kind r hv
  cases beq_iff_eq.mp isFold
  obtain ⟨a, b, c, items, first, f, rfl, ha, hb, hf, loop⟩ := (gives_fold _ _ _ _ _ _ _ _ _).mp hv
  cases same_index (b := a) i0 0 rfl rfl
  cases same_index (b := b) i1 1 rfl rfl
  cases same_index (b := c) i2 2 rfl rfl
  obtain ⟨l, k, id', types, eff, is, which⟩ := called _ _ _ hc
  subst is
  have which' : id' = text "standard/list.filter" := by
    rcases which with h | ⟨no, _⟩
    · exact h
    · have other : text "standard/list.filter" ≠ text "standard/list.map" := by decide +kernel
      exact absurd no other
  subst which'
  obtain ⟨a', b', its, g', made, shape, hx, hg, filtering, eq⟩ := (gives_filter _ _ _ _ _ _ _ _ _).mp ha
  cases eq
  rw [shape] at n0 n1
  cases same_index (b := a') n0 0 rfl rfl
  cases same_index (b := b') n1 1 rfl rfl
  obtain ⟨_, _, _, rfl⟩ := step_is _ _ _ _ _ _ _ hs
  refine (gives_fold _ _ _ _ _ _ _ _ _).mpr ⟨_, _, _, its, first, _, rfl, hx, hb,
    writes_filtered _ _ _ _ _ _ _ _ _ _ hg hf, ?_⟩
  exact fold_filter m its items g' f r 0 [] (Nat.zero_le _) filtering first loop

theorem map_over_map {id : Text} {targs targs' : List «shapes».«Type»} {args : List TE} {passed : List Text}
    {effects : «shapes».«Effects»} {a0 outer x g e : TE} {given between gives : «shapes».«Type»}
    {inner : «record args typeArgs» (List TE) (List «shapes».«Type»)}
    (hs : «inline».«composition» given between gives g outer = some (.ok e))
    (hc : «inline».«callTo» (text "standard/list.map") a0 = some (.ok (some inner)))
    (isMap : (id == text "standard/list.map") = true)
    (i0 : Trellis.index args 0 = some (.ok a0)) (i1 : Trellis.index args 1 = some (.ok outer))
    (n0 : Trellis.index inner.«args» 0 = some (.ok x)) (n1 : Trellis.index inner.«args» 1 = some (.ok g)) :
    Same (.«TDirect» id targs args passed effects) (.«TDirect» id targs' [x, e] passed effects) := by
  intro m line kind r hv
  cases beq_iff_eq.mp isMap
  obtain ⟨a, b, items, f, out, rfl, ha, hf, loop, rfl⟩ :=
    (gives_map _ _ _ _ _ (.inl rfl) _ _ _ _ _).mp hv
  cases same_index (b := a) i0 0 rfl rfl
  cases same_index (b := b) i1 1 rfl rfl
  obtain ⟨l, k, id', types, eff, is, which⟩ := called _ _ _ hc
  subst is
  have which' : id' = text "standard/list.map" ∨ id' = text "standard/spread.spreadMap" := by
    rcases which with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr h
  obtain ⟨a', b', its, g', made, shape, hx, hg, mapping, eq⟩ := (gives_map _ _ _ _ _ which' _ _ _ _ _).mp ha
  cases eq
  rw [shape] at n0 n1
  cases same_index (b := a') n0 0 rfl rfl
  cases same_index (b := b') n1 1 rfl rfl
  obtain ⟨_, _, _, _, rfl⟩ := composition_is _ _ _ _ _ _ hs
  refine (gives_map _ _ _ _ _ (.inl rfl) _ _ _ _ _).mpr ⟨_, _, its, _, out, rfl, hx,
    writes_composed _ _ _ _ _ _ _ _ _ _ hg hf, ?_, rfl⟩
  exact map_map m its items out g' f 0 [] [] rfl rfl (Nat.zero_le _) mapping loop

theorem sum_over_map (h : «types».«Types».Ops S X) {name : Text} {args : List TE} {about : «shapes».«Type»}
    {a0 list g : TE} {inner : «record args typeArgs» (List TE) (List «shapes».«Type»)} {s t : S}
    {made : «typed».«TNode»} (run : «inline».«summed» h inner list s = some (.ok made, t))
    (hc : «inline».«callTo» (text "standard/list.map") a0 = some (.ok (some inner)))
    (isSum : ¬ (name != text "sum") = true) (i0 : Trellis.index args 0 = some (.ok a0))
    (n1 : Trellis.index inner.«args» 1 = some (.ok g)) :
    Same (.«TBuiltin» name args about) made := by
  intro m line kind r hv
  have named : name = text "sum" := by simpa using isSum
  subst named
  obtain ⟨a, items, rfl, ha, loop⟩ := gives_sum _ _ _ _ _ _ _ hv
  cases same_index (b := a) i0 0 rfl rfl
  obtain ⟨l, k, id', types, eff, is, which⟩ := called _ _ _ hc
  subst is
  have which' : id' = text "standard/list.map" ∨ id' = text "standard/spread.spreadMap" := by
    rcases which with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr h
  obtain ⟨a', b', its, g', mapped, shape, hx, hg, mapping, eq⟩ := (gives_map _ _ _ _ _ which' _ _ _ _ _).mp ha
  cases eq
  obtain ⟨x, g'', line', zk, zero, ak, add, sl, sk, ta, outer, eff', seff, n0, n1', zeroIs, addIs, rfl⟩ :=
    summed_is _ _ _ _ _ _ run
  rw [shape] at n0 n1'
  cases same_index (b := a') n0 0 rfl rfl
  cases same_index (b := b') n1' 1 rfl rfl
  have hz : val m (.«TExpr» line' zk none zero) = some (.ok (some m.«zero»)) := by
    rcases zeroIs with rfl | rfl
    · exact val_int _ _ _
    · exact val_num _ _ _
  refine (gives_fold _ _ _ _ _ _ _ _ _).mpr ⟨_, _, _, its, m.«zero», _, rfl, hx, hz,
    writes_mapped _ _ _ _ _ _ _ _ _ _ hg (val_add m _ _ _ _ addIs), ?_⟩
  exact fold_map m its items g' .«Adding» r 0 [] rfl (Nat.zero_le _) mapping _ loop

theorem sound (h : «types».«Types».Ops S X) : Sound («inline».«fused» h) := by
  refine «inline».«fused».fixpoint_induct h Sound sound_admissible (fun w ih => ?_)
  intro node s made t run
  cases node
  case TDirect id typeArgs args passed effects =>
    simp only [pure_bind, bind_pure] at run
    peel run
    all_goals first
      | (cases pure_eq run
         exact Keeps.refl _)
      | skip
    all_goals
      refine Keeps.after ?_ (ih _ _ _ _ run)
      change Same _ _
      first
        | (apply fold_over_map <;> assumption)
        | (apply fold_over_filter <;> assumption)
        | (apply map_over_map <;> assumption)
  case TBuiltin name args about =>
    simp only [pure_bind, bind_pure] at run
    generalize isSummed : «inline».«summed» h = summing at run
    peel run
    all_goals first
      | (cases pure_eq run
         exact Keeps.refl _)
      | skip
    all_goals
      refine Keeps.after ?_ (Keeps.refl _)
      change Same _ _
      subst isSummed
      apply sum_over_map h <;> assumption
  all_goals
    cases pure_eq run
    exact Keeps.refl _

/-! A value is the same as itself. -/

theorem sameValue_self (v : Value) (b : Bool) (h : «claims».«sameValue» v v = some (.ok b)) : b = true := by
  induction n : sizeOf v using Nat.strongRecOn generalizing v b with
  | _ size ih =>
    subst n
    have pair : ∀ (f g : Value) (c : Bool), sizeOf f < sizeOf v → sizeOf g < sizeOf v →
        («claims».«sameValue» f f >>= fun one => if one = true then «claims».«sameValue» g g else pure false) =
          some (.ok c) →
          c = true := by
      intro f g c sf sg h
      obtain ⟨x, hx, h⟩ := (bind_ok _ _ _).mp h
      have := ih _ sf f x hx rfl
      subst this
      exact ih _ sg g c h rfl
    rw [«claims».«sameValue».eq_def] at h
    cases v with
    | «Data» text => simp [pure_ok] at h; exact h
    | «Adding» => simp [pure_ok] at h; exact h
    | «Mapped» f g =>
      simp only [bind_pure, pure_bind] at h
      exact pair f g b (by simp; omega) (by simp; omega) h
    | «Filtered» f g =>
      simp only [bind_pure, pure_bind] at h
      exact pair f g b (by simp; omega) (by simp; omega) h
    | «Composed» f g =>
      simp only [bind_pure, pure_bind] at h
      exact pair f g b (by simp; omega) (by simp; omega) h
    | «Items» items =>
      have held : ∀ x ∈ items, ∀ c, «claims».«sameValue» x x = some (.ok c) → c = true := by
        intro x hx c hc
        have := List.sizeOf_lt_of_mem hx
        exact ih _ (by simp; omega) x c hc rfl
      have all : ∀ (left : Nat) (at' : Int) (c : Bool), 0 ≤ at' → items.length - at'.toNat = left →
          «claims».«sameValues» items items at' = some (.ok c) → c = true := by
        intro left
        induction left with
        | zero =>
          intro at' c low count h
          rw [«claims».«sameValues».eq_def] at h
          have high : at' ≥ Trellis.length items := by
            unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
          simp [high, pure_ok] at h
          exact h
        | succ k more =>
          intro at' c low count h
          rw [«claims».«sameValues».eq_def] at h
          have high : ¬ at' ≥ Trellis.length items := by
            unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
          simp [high, bind_ok, pure_ok] at h
          obtain ⟨x, hx, y, hy, h⟩ := h
          rw [hx] at hy
          cases hy
          have item := held x (List.mem_of_getElem? (index_ok _ _ _ hx).2)
          rcases h with ⟨hs, _⟩ | ⟨_, next, hn, h⟩
          · exact absurd (item _ hs) Bool.false_ne_true
          · have := add_ok _ _ _ hn
            subst this
            exact more (at' + 1) c (by omega) (by omega) h
      simp [bind_ok, pure_ok] at h
      exact all _ 0 b (by omega) rfl h

theorem same_self (v : Option Value) : «claims».«same» v v ≠ some (.ok false) := by
  intro h
  rw [«claims».«same».eq_def] at h
  cases v with
  | none => simp [pure_ok] at h
  | some v =>
    simp [bind_ok, pure_ok] at h
    exact Bool.noConfusion (sameValue_self v false h)

/-! The claim. -/

theorem run_false (body : C Bool) (final : Empty → E (Unit × Unit) Empty Bool)
    (h : Trellis.run (handling (σ := Unit) (ε := Empty) (L := Unit) (A := Empty) () body final)
      = some (.ok false)) : ∃ t, body ((), ()) = some (.ok false, t) := by
  unfold Trellis.run handling at h
  simp only [ExceptT.run, ExceptT.mk] at h
  cases e : body ((), ()) with
  | none => rw [e] at h; cases h
  | some q =>
    obtain ⟨r, t⟩ := q
    rw [e] at h
    cases r with
    | ok v =>
      refine ⟨t, ?_⟩
      cases h
      rfl
    | error why =>
      cases why with
      | stop why => cases h
      | raised what =>
        cases what with
        | inl w => exact w.elim
        | inr w => exact w.elim

theorem Proof.«claims».«fusionKeepsValue».holds : Claim.«claims».«fusionKeepsValue».holds := by
  intro mean line kind node h
  rw [«claims».«fusionKeepsValue».eq_def] at h
  simp only [bind_pure, pure_bind, bind_assoc] at h
  obtain ⟨before, hbefore, h⟩ := (bind_ok _ _ _).mp h
  cases before with
  | none => simp [«claims».«isSome».eq_def, bind_ok, pure_ok] at h
  | some x =>
    have known : «claims».«isSome» (some x) = pure true := by rw [«claims».«isSome».eq_def]
    simp only [known, pure_bind, Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨t, h⟩ := run_false _ _ h
    obtain ⟨made, s1, gave, h⟩ := run_bind _ _ _ _ _ h
    obtain ⟨y, s2, hy, h⟩ := run_bind _ _ _ _ _ h
    have hy := lift_eq hy
    have same := lift_eq h
    rw [sound _ node _ made _ gave mean line kind x hbefore y hy] at same
    exact same_self _ same
