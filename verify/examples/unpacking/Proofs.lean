import Model
set_option linter.unusedSimpArgs false
open Trellis

abbrev TE := «typed».«TExpr»
abbrev Field := «typed».«TFieldValue»
abbrev Value := «claims».«Value»
abbrev Named := «record name value» Text Value
abbrev Meaning := «record apply truth» («claims».«Op» → List Value → M (Option Value)) (Value → M (Option Bool))

/-! What the claim's functions compute, over lists rather than places in them. -/

def fe : Field → TE | .«TFieldValue» _ value => value
def fn : Field → Text | .«TFieldValue» name _ => name

theorem fieldExpr_is (f : Field) : «copy».«fieldExpr» f = pure (fe f) := by
  cases f; simp [«copy».«fieldExpr», fe]

theorem fieldName_is (f : Field) : «claims».«fieldName» f = pure (fn f) := by
  cases f; simp [«claims».«fieldName», fn]

theorem map_is {α β : Type} (f : α → M β) (g : α → β) (same : ∀ a, f a = pure (g a)) (list : List α) :
    Trellis.map (m := M) list f = pure (list.map g) := by
  have : f = fun a => pure (g a) := funext same
  subst this
  exact List.mapM_pure

theorem map_fieldExpr (l : List Field) : Trellis.map (m := M) l «copy».«fieldExpr» = pure (l.map fe) :=
  map_is _ _ fieldExpr_is l

theorem map_fieldName (l : List Field) : Trellis.map (m := M) l «claims».«fieldName» = pure (l.map fn) :=
  map_is _ _ fieldName_is l

/-- What a name stands for: what it was last bound to. -/
def look (env : List Named) (wanted : Text) : Option Value :=
  (env.reverse.find? (fun b => b.«name» == wanted)).map (·.«value»)

theorem look_snoc (env : List Named) (b : Named) (wanted : Text) :
    look (env ++ [b]) wanted = if b.«name» == wanted then some b.«value» else look env wanted := by
  unfold look
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.find?_cons]
  cases h : b.«name» == wanted <;> simp

/-- Each operand in turn. -/
def values (m : Meaning) (env : List Named) : List TE → List Value → M (Option (List Value))
  | [], done => pure (some done)
  | e :: es, done => «claims».«valueOf» m e env >>= fun
    | some v => values m env es (done ++ [v])
    | none => pure none

/-- The names after the bindings. -/
def after (m : Meaning) : List Field → List Named → M (Option (List Named))
  | [], env => pure (some env)
  | f :: rest, env => «claims».«valueOf» m (fe f) env >>= fun
    | some v => after m rest (env ++ [⟨fn f, v⟩])
    | none => pure none

def letIn (m : Meaning) (bindings : List Field) (result : TE) (env : List Named) : M (Option Value) :=
  after m bindings env >>= fun
    | some env' => «claims».«valueOf» m result env'
    | none => pure none

theorem letIn_nil (m : Meaning) (result : TE) (env : List Named) :
    letIn m [] result env = «claims».«valueOf» m result env := rfl

theorem letIn_cons (m : Meaning) (f : Field) (rest : List Field) (result : TE) (env : List Named) :
    letIn m (f :: rest) result env = («claims».«valueOf» m (fe f) env >>= fun
      | some v => letIn m rest result (env ++ [⟨fn f, v⟩])
      | none => pure none) := by
  unfold letIn
  rw [after, bind_assoc]
  congr 1
  funext o
  cases o <;> simp

/-! The translated functions, when they give a value, give what these do. -/

theorem map_ok {α β : Type} (x : M α) (f : α → β) (b : β) :
    (f <$> x) = some (.ok b) ↔ ∃ a, x = some (.ok a) ∧ f a = b := by
  rw [map_eq_pure_bind, bind_ok]
  simp only [pure_ok]

theorem index_ok {α : Type} (list : List α) (at' : Int) (v : α) (h : Trellis.index list at' = some (.ok v)) :
    0 ≤ at' ∧ list[at'.toNat]? = some v := by
  unfold Trellis.index at h
  split at h
  · exact absurd h nofun
  · split at h
    · rw [pure_ok] at h; subst h; exact ⟨by omega, ‹_›⟩
    · exact absurd h nofun

theorem drop_of_get {α : Type} (list : List α) (n : Nat) (v : α) (h : list[n]? = some v) :
    list.drop n = v :: list.drop (n + 1) := by
  obtain ⟨small, same⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons small, same]

theorem add_ok (a b v : Int) (h : Trellis.add a b = some (.ok v)) : v = a + b :=
  ((checked_eq_ok _ _).mp h).2.symm

/-- Reading a field gives what is there, if anything is. -/
theorem read_field (items : List Value) (offset : Int) (x : Option Value)
    (h : ((do
      if (← if decide (offset ≥ 0) then do pure (decide (offset < Trellis.length items)) else pure false) then do
        pure (some (← Trellis.index items offset))
      else do pure none) : M (Option Value)) = some (.ok x)) :
    x = if 0 ≤ offset then items[offset.toNat]? else none := by
  by_cases low : 0 ≤ offset
  · unfold Trellis.length at h
    by_cases high : offset < Int.ofNat items.length
    · simp only [ge_iff_le, low, decide_true, if_true, high, pure_bind, bind_ok, pure_ok] at h ⊢
      obtain ⟨v, hv, h⟩ := h
      rw [← h, (index_ok _ _ _ hv).2]
    · have big : items.length ≤ offset.toNat := by simp only [Int.ofNat_eq_natCast] at high; omega
      simp only [ge_iff_le, low, decide_true, if_true, high, decide_false, pure_bind,
        Bool.false_eq_true, if_false, pure_ok] at h ⊢
      cases h
      rw [List.getElem?_eq_none big]
  · simp only [ge_iff_le, low, decide_false, Bool.false_eq_true, if_false, pure_bind, pure_ok] at h ⊢
    cases h
    rfl

theorem valuesOf_ok (m : Meaning) (es : List TE) (env : List Named) (at' : Int) (done : List Value)
    (r : Option (List Value)) (low : 0 ≤ at')
    (h : «claims».«valuesOf» m es env at' done = some (.ok r)) :
    values m env (es.drop at'.toNat) done = some (.ok r) := by
  induction n : es.length - at'.toNat generalizing at' done with
  | zero =>
    rw [«claims».«valuesOf»] at h
    have high : at' ≥ Trellis.length es := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, pure_ok] at h
    rw [List.drop_eq_nil_of_le (by omega), values, pure_ok]; exact h
  | succ k ih =>
    rw [«claims».«valuesOf»] at h
    have high : ¬ at' ≥ Trellis.length es := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨e, he, o, ho, h⟩ := h
    rw [drop_of_get _ _ _ (index_ok _ _ _ he).2, values, bind_ok]
    refine ⟨o, ho, ?_⟩
    cases o with
    | none => simpa using h
    | some v =>
      simp [bind_ok, map_ok] at h
      obtain ⟨next, hn, h⟩ := h
      have := add_ok _ _ _ hn
      subst this
      have := ih (at' + 1) (done ++ [v]) (by omega) h (by omega)
      rwa [show (at' + 1).toNat = at'.toNat + 1 by omega] at this

theorem within_ok (m : Meaning) (bs : List Field) (result : TE) (at' : Int) (env : List Named)
    (r : Option Value) (low : 0 ≤ at')
    (h : «claims».«within» m bs at' result env = some (.ok r)) :
    letIn m (bs.drop at'.toNat) result env = some (.ok r) := by
  induction n : bs.length - at'.toNat generalizing at' env with
  | zero =>
    rw [«claims».«within»] at h
    have high : at' ≥ Trellis.length bs := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high] at h
    rw [List.drop_eq_nil_of_le (by omega), letIn_nil]; exact h
  | succ k ih =>
    rw [«claims».«within»] at h
    have high : ¬ at' ≥ Trellis.length bs := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨f, hf, h⟩ := h
    rw [drop_of_get _ _ _ (index_ok _ _ _ hf).2, letIn_cons, bind_ok]
    cases f with
    | TFieldValue name value =>
      simp [bind_ok, pure_ok, map_ok] at h
      obtain ⟨o, ho, h⟩ := h
      refine ⟨o, ho, ?_⟩
      cases o with
      | none => simpa using h
      | some v =>
        simp [bind_ok, map_ok] at h
        obtain ⟨next, hn, h⟩ := h
        have := add_ok _ _ _ hn
        subst this
        have := ih (at' + 1) (env ++ [⟨name, v⟩]) (by omega) h (by omega)
        rwa [show (at' + 1).toNat = at'.toNat + 1 by omega] at this

theorem lookUp_ok (env : List Named) (wanted : Text) (at' : Int) (r : Option Value)
    (high : at' < env.length)
    (h : «claims».«lookUp» env wanted at' = some (.ok r)) :
    r = look (env.take (at' + 1).toNat) wanted := by
  induction n : (at' + 1).toNat generalizing at' with
  | zero =>
    rw [«claims».«lookUp»] at h
    have below : at' < 0 := by omega
    simp [below, pure_ok] at h
    simp [look, ← h]
  | succ k ih =>
    rw [«claims».«lookUp»] at h
    have low : ¬ at' < 0 := by omega
    simp [low, bind_ok, map_ok] at h
    obtain ⟨b, hb, h⟩ := h
    have got := (index_ok _ _ _ hb).2
    have k_is : at'.toNat = k := by omega
    rw [k_is] at got
    rw [List.take_add_one, got]
    simp only [Option.toList_some]
    rw [look_snoc]
    split at h
    · rename_i same
      simp [bind_ok, pure_ok, map_ok] at h
      obtain ⟨b', hb', h⟩ := h
      have got' := (index_ok _ _ _ hb').2
      rw [k_is, got] at got'
      cases got'
      simp [same, ← h]
    · rename_i differs
      simp [bind_ok, map_ok] at h
      obtain ⟨next, hn, h⟩ := h
      have : next = at' - 1 := ((checked_eq_ok _ _).mp hn).2.symm
      subst this
      simp [differs]
      have := ih (at' - 1) (by omega) h (by omega)
      exact this

theorem local_ok (env : List Named) (wanted : Text) (r : Option Value)
    (h : (Trellis.sub (Trellis.length env) 1 >>= fun last => «claims».«lookUp» env wanted last) = some (.ok r)) :
    r = look env wanted := by
  rw [bind_ok] at h
  obtain ⟨last, hl, h⟩ := h
  have : last = Trellis.length env - 1 := ((checked_eq_ok _ _).mp hl).2.symm
  unfold Trellis.length at this
  simp only [Int.ofNat_eq_natCast] at this
  have := lookUp_ok env wanted last r (by omega) h
  rwa [List.take_of_length_le (by omega)] at this

theorem applied_ok (m : Meaning) (op : «claims».«Op») (es : List TE) (env : List Named) (r : Option Value)
    (h : «claims».«applied» m op es env = some (.ok r)) :
    ∃ o, values m env es [] = some (.ok o) ∧
      (match o with | some vs => m.«apply» op vs | none => (pure none : M (Option Value))) = some (.ok r) := by
  rw [«claims».«applied»] at h
  simp [bind_ok, pure_ok, map_ok] at h
  obtain ⟨o, ho, h⟩ := h
  have := valuesOf_ok m es env 0 [] o (by omega) ho
  simp at this
  refine ⟨o, this, ?_⟩
  cases o <;> simpa using h

theorem binary_is (m : Meaning) (line : Int) (kind : «shapes».«Type») (coercion : Option «typed».«Coercion»)
    (operator : Text) (left right : TE) (about : «shapes».«Type») (env : List Named) :
    «claims».«valueOf» m (.«TExpr» line kind coercion (.«TBinary» operator left right about)) env =
      if (operator == text "&&" || operator == text "||") = true then
        («claims».«valueOf» m left env >>= fun
          | some first => m.«truth» first >>= fun
            | some held => if (held == (operator == text "||")) = true then pure (some first)
                else «claims».«valueOf» m right env
            | none => pure none
          | none => pure none)
      else «claims».«applied» m (.«OBinary» operator about) [left, right] env := by
  rw [«claims».«valueOf».eq_def]
  dsimp only
  cases (operator == text "&&") <;> cases (operator == text "||") <;> simp <;> rfl

/-! A value is the same as itself. -/

theorem sameValue_self (v : Value) (b : Bool) (h : «claims».«sameValue» v v = some (.ok b)) : b = true := by
  induction n : sizeOf v using Nat.strongRecOn generalizing v b with
  | _ size ih =>
    subst n
    rw [«claims».«sameValue».eq_def] at h
    cases v with
    | Atom text => simp [pure_ok] at h; exact h
    | Group items =>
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
          simp [high, bind_ok, pure_ok, map_ok] at h
          obtain ⟨x, hx, y, hy, h⟩ := h
          rw [hx] at hy
          cases hy
          have item := held x (List.mem_of_getElem? (index_ok _ _ _ hx).2)
          rcases h with ⟨hs, _⟩ | ⟨_, next, hn, h⟩
          · exact absurd (item _ hs) Bool.false_ne_true
          · have := add_ok _ _ _ hn
            subst this
            exact more (at' + 1) c (by omega) (by omega) h
      simp [bind_ok, pure_ok, map_ok] at h
      exact all _ 0 b (by omega) rfl h

theorem same_self (v : Option Value) : «claims».«same» v v ≠ some (.ok false) := by
  intro h
  rw [«claims».«same».eq_def] at h
  cases v with
  | none => simp [pure_ok] at h
  | some v =>
    simp [bind_ok, pure_ok, map_ok] at h
    exact Bool.noConfusion (sameValue_self v false h)

/-! What is run inside the `try`. -/

abbrev S := Unit × (Bool × Unit)
abbrev X := Empty ⊕ Empty
abbrev C (α : Type) := Trellis.E S X α

/-- Once something is needed whole, it stays so. -/
def Sticky {α : Type} (x : C α) : Prop := ∀ s p, x s = some p → s.2.1 = true → p.2.2.1 = true

theorem Sticky.pure {α : Type} (a : α) : Sticky (Pure.pure a : C α) := by
  intro s p h set
  rw [pure_run] at h
  cases h
  exact set

theorem Sticky.bind {α β : Type} {x : C α} {f : α → C β} (hx : Sticky x) (hf : ∀ a, Sticky (f a)) :
    Sticky (x >>= f) := by
  intro s p h set
  rw [bind_run] at h
  cases e : x s with
  | none => rw [e] at h; cases h
  | some q =>
    obtain ⟨r, t⟩ := q
    rw [e] at h
    have kept := hx s _ e set
    cases r with
    | ok a => exact hf a t p h kept
    | error why => cases h; exact kept

theorem Sticky.lift {α : Type} (x : M α) : Sticky (liftM x : C α) := by
  intro s p h set
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r => cases h; exact set

theorem Sticky.set : Sticky (Trellis.write (fun l => (true, l.2)) : C Unit) := by
  intro s p h _
  obtain ⟨a, b⟩ := s
  rw [write_run] at h
  cases h
  rfl

theorem Sticky.map {α β : Type} (f : α → C β) (each : ∀ a, Sticky (f a)) (l : List α) :
    Sticky (Trellis.map (m := C) l f) := by
  unfold Trellis.map
  induction l with
  | nil => rw [List.mapM_nil]; exact .pure _
  | cons a rest ih =>
    rw [List.mapM_cons]
    exact .bind (each a) (fun _ => .bind ih (fun _ => .pure _))

open Lean.Order in
theorem sticky_admissible {α : Type} : admissible (fun x : C α => Sticky x) := by
  refine admissible_pi_apply (fun (s : S) (o : Option (Except (Why X) α × S)) =>
    ∀ p, o = some p → s.2.1 = true → p.2.2.1 = true) (fun s => ?_)
  exact admissible_pi _ (fun p => Option.admissible_eq_some (s.2.1 = true → p.2.2.1 = true) p)

open Lean.Order in
theorem sticky_all {α β : Type} : admissible (fun w : α → C β => ∀ a, Sticky (w a)) :=
  admissible_pi_apply (fun _ x => Sticky x) (fun _ => sticky_admissible)

syntax "sticky" : tactic
macro_rules
  | `(tactic| sticky) => `(tactic| repeat' (first
      | exact Sticky.pure _
      | exact Sticky.lift _
      | exact Sticky.set
      | refine Sticky.bind ?_ (fun _ => ?_)
      | refine Sticky.map _ (fun _ => ?_) _
      | apply_assumption
      | split))

open Lean.Order in
theorem walk_sticky (c : TE → C (Option TE)) (each : ∀ e, Sticky (c e)) :
    (∀ e, Sticky («unpack».«walk» e c)) ∧ (∀ b, Sticky («unpack».«walkBody» b c)) ∧
    (∀ n, Sticky («unpack».«walkNode» n c)) ∧ (∀ l, Sticky («unpack».«walkAll» l c)) ∧
    (∀ o, Sticky («unpack».«walkOption» o c)) ∧ (∀ l, Sticky («unpack».«walkFields» l c)) := by
  have all := «unpack».«walk».mutual_fixpoint_induct c
    (motive_1 := fun w => ∀ a, Sticky (w a)) (motive_2 := fun w => ∀ a, Sticky (w a))
    (motive_3 := fun w => ∀ a, Sticky (w a)) (motive_4 := fun w => ∀ a, Sticky (w a))
    (motive_5 := fun w => ∀ a, Sticky (w a)) (motive_6 := fun w => ∀ a, Sticky (w a))
    (motive_7 := fun w => ∀ a, Sticky (w a)) (motive_8 := fun w => ∀ a, Sticky (w a))
    (motive_9 := fun w => ∀ a, Sticky (w a)) (motive_10 := fun w => ∀ a, Sticky (w a))
    (motive_11 := fun w => ∀ a, Sticky (w a)) (motive_12 := fun w => ∀ a, Sticky (w a))
    (motive_13 := fun w => ∀ a, Sticky (w a))
    sticky_all sticky_all sticky_all sticky_all sticky_all sticky_all sticky_all sticky_all sticky_all
    sticky_all sticky_all sticky_all sticky_all
  have done := all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨done.1, done.2.2.2.1, done.2.1, done.2.2.2.2.2.2.2.2.2.2.2.2, done.2.2.2.2.2.2.2.2.2.1,
      done.2.2.2.2.2.2.2.2.2.2.2.1⟩
  all_goals (intros; (try dsimp only); sticky)

theorem walkNode_sticky (c : TE → C (Option TE)) (each : ∀ e, Sticky (c e)) (n : «typed».«TNode») :
    Sticky («unpack».«walkNode» n c) := (walk_sticky c each).2.2.1 n

/-! The handlers the claim gives. -/

def tys : «types».«Types».Ops S X := { «newVar» := (fun «allowed_» => do { return (0 : Int) }), «variables» := (fun _ => do { return (0 : Int) }), «variable» := (fun «at_» => do { return («record allowed bound».mk ([] : (List Trellis.Text)) (Option.none : (Option «shapes».«Type»))) }), «setVariable» := (fun «at_» «state_» => do { return () }), «newMeta» := (fun _ => do { return (0 : Int) }), «meta» := (fun «at_» => do { return ([] : (List Trellis.Text)) }), «setMeta» := (fun «at_» «found_» => do { return () }), «metaGiven» := (fun «at_» => do { return [] }), «setMetaGiven» := (fun «at_» «found_» => do { return () }) }

def nds : «unpack».«Needs».Ops S X := { «whole» := (fun «name_» => do { let v := true; Trellis.write (fun l => (v, l.2)); return () }) }

theorem whole_sticky (name : Text) : Sticky (nds.«whole» name) := by
  unfold nds; dsimp only
  exact .bind .set (fun _ => .pure _)

open Lean.Order in
theorem clear_sticky (names : Trellis.Map Text (List «shapes».«Field»)) :
    ∀ pattern, Sticky («unpack».«clear» nds names pattern) := by
  apply «unpack».«clear».fixpoint_induct nds names (fun w => ∀ a, Sticky (w a))
  · exact sticky_all
  · intros
    (try dsimp only)
    repeat' (first
      | exact Sticky.pure _
      | exact Sticky.lift _
      | exact whole_sticky _
      | refine Sticky.bind ?_ (fun _ => ?_)
      | refine Sticky.map _ (fun _ => ?_) _
      | apply_assumption
      | split)

theorem mentioned_sticky (names : Trellis.Map Text (List «shapes».«Field»)) (e : TE) :
    Sticky («unpack».«mentioned» nds names e) := by
  rw [«unpack».«mentioned».eq_def]
  repeat' (first
    | exact Sticky.pure _
    | exact Sticky.lift _
    | exact whole_sticky _
    | refine Sticky.bind ?_ (fun _ => ?_)
    | split)

theorem shadowed_sticky (names : Trellis.Map Text (List «shapes».«Field»)) (arm : «typed».«TArm») :
    Sticky («unpack».«shadowed» nds names arm) := by
  rw [«unpack».«shadowed».eq_def]
  repeat' (first
    | exact Sticky.pure _
    | exact clear_sticky _ _
    | refine Sticky.bind ?_ (fun _ => ?_)
    | split)

abbrev Plan := «record effects params records result types» «shapes».«Effects» (List Text)
  (List (Option (List «shapes».«Field»))) «shapes».«Type» (List «shapes».«Type»)
abbrev noPlans : Trellis.Map Text Plan := Trellis.Map.empty
abbrev Records := Trellis.Map Text (List «shapes».«Field»)

abbrev lookFor (records : Records) (e : TE) : C (Option TE) := do
  Pure.pure (← «unpack».«visit» tys nds noPlans records e)

theorem takesFields_none (id : Text) (at' : Int) : «unpack».«takesFields» noPlans id at' = pure false := by
  rw [«unpack».«takesFields».eq_def]
  rfl

theorem lift_pure_bind {α β : Type} (a : α) (f : α → C β) : (liftM (Pure.pure a : M α) >>= f) = f a := by
  funext s; rfl

open Lean.Order in
theorem visit_both_sticky (records : Records) :
    (∀ e, Sticky («unpack».«visit» tys nds noPlans records e)) ∧
      (∀ id args at', Sticky («unpack».«visitArgs» tys nds noPlans records id args at')) := by
  have all := «unpack».«visit».mutual_fixpoint_induct tys nds noPlans records
    (motive_1 := fun w => ∀ a, Sticky (w a)) (motive_2 := fun w => ∀ a b c, Sticky (w a b c))
    sticky_all (admissible_pi_apply (β := fun _ : Text => List TE → Int → C Unit) (fun _ x => ∀ b c, Sticky (x b c))
      (fun _ => admissible_pi_apply (β := fun _ : List TE => Int → C Unit) (fun _ y => ∀ c, Sticky (y c))
        (fun _ => sticky_all)))
  have done := all ?_ ?_
  · exact done
  all_goals clear all
  all_goals intros
  all_goals (try dsimp only)
  all_goals (repeat' (first
      | with_reducible exact Sticky.pure _
      | with_reducible exact Sticky.lift _
      | with_reducible exact whole_sticky _
      | with_reducible exact Sticky.map _ (shadowed_sticky _) _
      | with_reducible exact (walk_sticky _ (mentioned_sticky _)).2.1 _
      | with_reducible exact (walk_sticky _ (by assumption)).1 _
      | with_reducible refine Sticky.bind ?_ (fun _ => ?_)
      | with_reducible exact (by assumption : ∀ (a : Text) (b : List TE) (c : Int), Sticky _) _ _ _
      | simp only [takesFields_none, lift_pure_bind, Bool.false_eq_true, if_false, pure_bind]
      | split))

theorem visit_sticky (records : Records) (e : TE) :
    Sticky («unpack».«visit» tys nds noPlans records e) := (visit_both_sticky records).1 e

theorem lookFor_sticky (records : Records) : ∀ e, Sticky (lookFor records e) := by
  intro e
  unfold lookFor
  sticky
  exact visit_sticky records e

/-! What a run that ends with nothing needed whole says of its steps. -/

def Ran {α : Type} (x : C α) (a : α) : Prop := ∃ s t, x s = some (.ok a, t) ∧ t.2.1 = false
def Gave {α : Type} (x : C α) (a : α) : Prop := ∃ s t, x s = some (.ok a, t)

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

theorem Ran.bind {α β : Type} {x : C α} {f : α → C β} {b : β} (h : Ran (x >>= f) b)
    (sf : ∀ a, Sticky (f a)) : ∃ a, Ran x a ∧ Ran (f a) b := by
  obtain ⟨s, u, h, clear⟩ := h
  obtain ⟨a, t, hx, hf⟩ := run_bind _ _ _ _ _ h
  have : t.2.1 = false := by
    cases set : t.2.1 with
    | false => rfl
    | true => have := sf a t _ hf set; rw [clear] at this; cases this
  exact ⟨a, ⟨s, t, hx, this⟩, ⟨t, u, hf, clear⟩⟩

theorem Gave.bind {α β : Type} {x : C α} {f : α → C β} {b : β} (h : Gave (x >>= f) b) :
    ∃ a, Gave x a ∧ Gave (f a) b := by
  obtain ⟨s, u, h⟩ := h
  obtain ⟨a, t, hx, hf⟩ := run_bind _ _ _ _ _ h
  exact ⟨a, ⟨s, t, hx⟩, ⟨t, u, hf⟩⟩

theorem Ran.gave {α : Type} {x : C α} {a : α} (h : Ran x a) : Gave x a := by
  obtain ⟨s, t, h, _⟩ := h
  exact ⟨s, t, h⟩

theorem Gave.pure {α : Type} {a b : α} (h : Gave (Pure.pure a : C α) b) : a = b := by
  obtain ⟨s, t, h⟩ := h
  rw [pure_run] at h
  cases h
  rfl

theorem Gave.lift {α : Type} {x : M α} {a : α} (h : Gave (liftM x : C α) a) : x = some (.ok a) := by
  obtain ⟨s, t, h⟩ := h
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r =>
    cases r with
    | ok v => cases h; rfl
    | error why => cases h

/-! The compiler's small functions. -/

/-- The name an expression reads, or the empty one. -/
def ln : TE → Text
  | .«TExpr» _ _ none (.«TLocal» name) => name
  | _ => text ""

theorem localName_is (e : TE) : «unpack».«localName» e = pure (ln e) := by
  rw [«unpack».«localName».eq_def]
  obtain ⟨line, kind, coercion, node⟩ := e
  cases coercion with
  | some c => rfl
  | none => cases node <;> rfl

theorem ln_local (e : TE) (name : Text) (h : ln e = name) (real : name ≠ text "") :
    ∃ line kind, e = .«TExpr» line kind none (.«TLocal» name) := by
  obtain ⟨line, kind, coercion, node⟩ := e
  cases coercion with
  | some c => exact absurd h.symm real
  | none =>
    cases node
    case TLocal found => exact ⟨line, kind, by rw [show found = name from h]⟩
    all_goals exact absurd h.symm real

theorem isSome_is (o : Option (List «shapes».«Field»)) : «unpack».«isSome» o = pure o.isSome := by
  rw [«unpack».«isSome».eq_def]
  cases o <;> rfl

theorem records_get (param : Text) (fields : List «shapes».«Field») (name : Text) :
    Trellis.Map.get (Trellis.Map.set (Trellis.Map.empty : Records) param fields) name =
      if name = param then some fields else none := by
  split
  · rename_i h; subst h; exact Trellis.Map.get_set_self _ _ _
  · rename_i h; rw [Trellis.Map.get_set_other _ _ _ _ h]; rfl

/-! The walk. -/

abbrev divert (records : Records) (e : TE) : C (Option TE) := do
  Pure.pure (← «unpack».«redirected» tys noPlans records e)

/-- What the walk does with what `change` gave. -/
theorem walk_gave (c : TE → C (Option TE)) (line : Int) (kind : «shapes».«Type»)
    (coercion : Option «typed».«Coercion») (node : «typed».«TNode») (e' : TE)
    (h : Gave («unpack».«walk» (.«TExpr» line kind coercion node) c) e') :
    ∃ o, Gave (c (.«TExpr» line kind coercion node)) o ∧ match o with
      | some made => made = e'
      | none => ∃ node', Gave («unpack».«walkNode» node c) node' ∧ e' = .«TExpr» line kind coercion node' := by
  rw [«unpack».«walk».eq_def] at h
  obtain ⟨o, hc, h⟩ := h.bind
  refine ⟨o, hc, ?_⟩
  cases o with
  | some made => exact Gave.pure h
  | none =>
    obtain ⟨node', hn, h⟩ := h.bind
    exact ⟨node', hn, (Gave.pure h).symm⟩

theorem walk_ran (c : TE → C (Option TE)) (sticky : ∀ e, Sticky (c e)) (line : Int) (kind : «shapes».«Type»)
    (coercion : Option «typed».«Coercion») (node : «typed».«TNode») (e' : TE)
    (h : Ran («unpack».«walk» (.«TExpr» line kind coercion node) c) e') :
    ∃ o, Ran (c (.«TExpr» line kind coercion node)) o ∧ (o = none → ∃ node', Ran («unpack».«walkNode» node c) node') := by
  have walked := walk_sticky c sticky
  rw [«unpack».«walk».eq_def] at h
  obtain ⟨o, hc, h⟩ := h.bind (fun o => by
    cases o with
    | some made => exact .pure _
    | none =>
      refine .bind ?_ (fun _ => .pure _)
      exact walkNode_sticky c sticky node)
  refine ⟨o, hc, fun none => ?_⟩
  subst none
  obtain ⟨node', hn, _⟩ := h.bind (fun _ => .pure _)
  exact ⟨node', hn⟩

/-! Each list the walk goes through. -/

/-- Both runs of the walk go through `e` and give `e'`. -/
def Walked (records : Records) (e e' : TE) : Prop :=
  (∃ a, Ran («unpack».«walk» e (lookFor records)) a) ∧ Gave («unpack».«walk» e (divert records)) e'

inductive All (records : Records) : List TE → List TE → Prop
  | nil : All records [] []
  | cons {e e' : TE} {es es' : List TE} : Walked records e e' → All records es es' → All records (e :: es) (e' :: es')

theorem walkAll_ran_cons (c : TE → C (Option TE)) (sticky : ∀ e, Sticky (c e)) (e : TE) (es : List TE)
    (r : List TE) (h : Ran («unpack».«walkAll» (e :: es) c) r) :
    (∃ a, Ran («unpack».«walk» e c) a) ∧ (∃ b, Ran («unpack».«walkAll» es c) b) := by
  have walked := walk_sticky c sticky
  rw [«unpack».«walkAll».eq_def] at h
  dsimp only at h
  obtain ⟨a, ha, h⟩ := h.bind (fun a => .bind (.pure _) (fun _ => .bind (walked.2.2.2.1 es) (fun _ => .pure _)))
  obtain ⟨a', _, h⟩ := h.bind (fun _ => .bind (walked.2.2.2.1 es) (fun _ => .pure _))
  obtain ⟨b, hb, _⟩ := h.bind (fun _ => .pure _)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

theorem walkAll_gave_cons (c : TE → C (Option TE)) (e : TE) (es r : List TE)
    (h : Gave («unpack».«walkAll» (e :: es) c) r) :
    ∃ a b, Gave («unpack».«walk» e c) a ∧ Gave («unpack».«walkAll» es c) b ∧ r = a :: b := by
  rw [«unpack».«walkAll».eq_def] at h
  dsimp only at h
  obtain ⟨a, ha, h⟩ := h.bind
  obtain ⟨a', ha', h⟩ := h.bind
  obtain ⟨b, hb, h⟩ := h.bind
  have := Gave.pure ha'
  subst this
  exact ⟨a, b, ha, hb, (Gave.pure h).symm⟩

theorem walkAll_ran (c : TE → C (Option TE)) (sticky : ∀ e, Sticky (c e)) (es : List TE)
    (ran : ∃ r, Ran («unpack».«walkAll» es c) r) : ∀ e ∈ es, ∃ a, Ran («unpack».«walk» e c) a := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨r, ran⟩ := ran
    obtain ⟨first, rest⟩ := walkAll_ran_cons c sticky _ _ _ ran
    intro x hx
    cases hx with
    | head => exact first
    | tail _ hx => exact ih rest x hx

theorem walkAll_all (records : Records) (es es' : List TE)
    (ran : ∀ e ∈ es, ∃ a, Ran («unpack».«walk» e (lookFor records)) a)
    (gave : Gave («unpack».«walkAll» es (divert records)) es') : All records es es' := by
  induction es generalizing es' with
  | nil =>
    rw [«unpack».«walkAll».eq_def] at gave
    have := Gave.pure gave
    subst this
    exact .nil
  | cons e es ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := walkAll_gave_cons _ _ _ _ gave
    exact .cons ⟨ran e (.head _), ha⟩ (ih b (fun x hx => ran x (.tail _ hx)) hb)

/-- The same for the bindings of a `TLetIn`, or the values of a record. -/
inductive AllFields (records : Records) : List Field → List Field → Prop
  | nil : AllFields records [] []
  | cons {name : Text} {e e' : TE} {fs fs' : List Field} : Walked records e e' → AllFields records fs fs' →
      AllFields records (.«TFieldValue» name e :: fs) (.«TFieldValue» name e' :: fs')

theorem walkFields_all (records : Records) (fs fs' : List Field)
    (ran : ∃ r, Ran («unpack».«walkFields» fs (lookFor records)) r)
    (gave : Gave («unpack».«walkFields» fs (divert records)) fs') : AllFields records fs fs' := by
  have walked := walk_sticky _ (lookFor_sticky records)
  induction fs generalizing fs' with
  | nil =>
    rw [«unpack».«walkFields».eq_def] at gave
    have := Gave.pure gave
    subst this
    exact .nil
  | cons f fs ih =>
    obtain ⟨name, value⟩ := f
    obtain ⟨r, ran⟩ := ran
    rw [«unpack».«walkFields».eq_def] at ran gave
    dsimp only at ran gave
    obtain ⟨a, ha, ran⟩ := ran.bind
      (fun a => .bind (.pure _) (fun _ => .bind (walked.2.2.2.2.2 fs) (fun _ => .pure _)))
    obtain ⟨_, _, ran⟩ := ran.bind (fun _ => .bind (walked.2.2.2.2.2 fs) (fun _ => .pure _))
    obtain ⟨b, hb, _⟩ := ran.bind (fun _ => .pure _)
    obtain ⟨a', ha', gave⟩ := gave.bind
    obtain ⟨a'', ha'', gave⟩ := gave.bind
    obtain ⟨b', hb', gave⟩ := gave.bind
    have := Gave.pure ha''
    subst this
    have := Gave.pure gave
    subst this
    exact .cons ⟨⟨a, ha⟩, ha'⟩ (ih b' ⟨b, hb⟩ hb')

/-! What `redirected` gives, and what `visit` found where it went on. -/

theorem run_kept {α : Type} {x : C α} {s : S} {p : Except (Why X) α × S} (h : x s = some p)
    (set : s.2.1 = true) (sx : Sticky x) : p.2.2.1 = true := sx s p h set

theorem whole_sets (name : Text) (s : S) (p : Except (Why X) Unit × S) (h : nds.«whole» name s = some p) :
    p.2.2.1 = true := by
  obtain ⟨a, l⟩ := s
  cases h
  rfl

theorem divert_gave (records : Records) (line : Int) (kind : «shapes».«Type»)
    (coercion : Option «typed».«Coercion») (node : «typed».«TNode») (o : Option TE)
    (h : Gave (divert records (.«TExpr» line kind coercion node)) o) :
    match node with
    | .«TField» record offset =>
      (records.get (ln record) = none ∧ o = none) ∨
      (∃ fields name type, records.get (ln record) = some fields ∧
        Trellis.index fields offset = some (.ok (.«Field» name type)) ∧
        o = some (.«TExpr» line kind coercion (.«TLocal» (ln record ++ text "." ++ name))))
    | _ => o = none := by
  have ha : Gave («unpack».«redirected» tys noPlans records (.«TExpr» line kind coercion node)) o := by
    simpa [divert] using h
  rw [«unpack».«redirected».eq_def] at ha
  dsimp only at ha
  cases node
  case TField record offset =>
    dsimp only at ha ⊢
    obtain ⟨n, hn, ha⟩ := ha.bind
    obtain ⟨n', hn', ha⟩ := ha.bind
    have hn := Gave.lift hn
    rw [localName_is, pure_ok] at hn
    subst hn
    have := Gave.pure hn'
    subst this
    have hr := ha
    cases found : records.get (ln record) with
    | none =>
      rw [found] at hr
      exact .inl ⟨rfl, (Gave.pure hr).symm⟩
    | some fields =>
      rw [found] at hr
      dsimp only at hr
      obtain ⟨f, hf, hr⟩ := hr.bind
      obtain ⟨called, hc, hr⟩ := hr.bind
      have hf := Gave.lift hf
      have hc := Gave.lift hc
      obtain ⟨name, type⟩ := f
      rw [«unpack».«fieldName».eq_def] at hc
      dsimp only at hc
      rw [pure_ok] at hc
      subst hc
      exact .inr ⟨fields, name, type, rfl, hf, (Gave.pure hr).symm⟩
  case TDirect id types args passed effects =>
    dsimp only at ha ⊢
    rw [show (noPlans.get id) = none from rfl] at ha
    exact (Gave.pure ha).symm
  all_goals exact (Gave.pure ha).symm

theorem look_local (records : Records) (line : Int) (kind : «shapes».«Type»)
    (coercion : Option «typed».«Coercion») (name : Text) (o : Option TE)
    (h : Ran (lookFor records (.«TExpr» line kind coercion (.«TLocal» name))) o) :
    records.get name = none ∧ o ≠ none := by
  have ha : Ran («unpack».«visit» tys nds noPlans records (.«TExpr» line kind coercion (.«TLocal» name))) o := by
    simpa [lookFor] using h
  rw [«unpack».«visit».eq_def] at ha
  dsimp only at ha
  obtain ⟨s, u, ha, clear⟩ := ha
  obtain ⟨b, t, hb, ha⟩ := run_bind _ _ _ _ _ ha
  have hb := Gave.lift ⟨s, t, hb⟩
  rw [isSome_is, pure_ok] at hb
  subst hb
  cases found : records.get name with
  | none =>
    rw [found] at ha
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, pure_bind, pure_run] at ha
    cases ha
    exact ⟨rfl, nofun⟩
  | some fields =>
    rw [found] at ha
    simp only [Option.isSome_some, if_true, bind_assoc, pure_bind] at ha
    obtain ⟨_, v, hw, ha⟩ := run_bind _ _ _ _ _ ha
    have := run_kept ha (whole_sets _ _ _ hw) (by sticky)
    rw [clear] at this
    cases this

syntax "visiting " ident : tactic
macro_rules
  | `(tactic| visiting $records) => `(tactic| with_reducible repeat' (first
      | exact Sticky.pure _
      | exact Sticky.lift _
      | exact (visit_both_sticky $records).2 _ _ _
      | exact (walk_sticky _ (lookFor_sticky $records)).1 _
      | refine Sticky.bind ?_ (fun _ => ?_)
      | split))

theorem visitArgs_all (records : Records) (id : Text) (args : List TE) (at' : Int) (low : 0 ≤ at') (s u : S)
    (h : «unpack».«visitArgs» tys nds noPlans records id args at' s = some (.ok (), u)) (clear : u.2.1 = false) :
    ∀ e ∈ args.drop at'.toNat, ∃ r, Ran («unpack».«walk» e (lookFor records)) r := by
  have walked := walk_sticky _ (lookFor_sticky records)
  have later := (visit_both_sticky records).2
  induction n : args.length - at'.toNat generalizing at' s u with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length args := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have ran : Ran («unpack».«visitArgs» tys nds noPlans records id args at') () := ⟨s, u, h, clear⟩
    rw [«unpack».«visitArgs».eq_def] at ran
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, takesFields_none, lift_pure_bind,
      Bool.not_false, if_true, bind_assoc] at ran
    obtain ⟨e, he, ran⟩ := ran.bind (fun _ => by visiting records)
    have he := Gave.lift he.gave
    obtain ⟨r, hr, ran⟩ := ran.bind (fun _ => by visiting records)
    obtain ⟨next, hn, ran⟩ := ran.bind (fun _ => by visiting records)
    have hn := add_ok _ _ _ (Gave.lift hn.gave)
    subst hn
    obtain ⟨w, t, ran, clear'⟩ := ran
    obtain ⟨_, v, more, done⟩ := run_bind _ _ _ _ _ ran
    rw [pure_run] at done
    cases done
    rw [drop_of_get _ _ _ (index_ok _ _ _ he).2]
    intro x hx
    cases hx with
    | head => exact ⟨r, hr⟩
    | tail _ hx =>
      rw [show at'.toNat + 1 = (at' + 1).toNat by omega] at hx
      exact ih (at' + 1) (by omega) w _ more clear' (by omega) x hx

theorem visit_call (records : Records) (line : Int) (kind : «shapes».«Type»)
    (coercion : Option «typed».«Coercion») (id : Text) (types : List «shapes».«Type») (args : List TE)
    (passed : List Text) (effects : «shapes».«Effects») (o : Option TE)
    (h : Ran (lookFor records (.«TExpr» line kind coercion (.«TDirect» id types args passed effects))) o) :
    o ≠ none ∧ ∀ e ∈ args, ∃ r, Ran («unpack».«walk» e (lookFor records)) r := by
  have ha : Ran («unpack».«visit» tys nds noPlans records
      (.«TExpr» line kind coercion (.«TDirect» id types args passed effects))) o := by simpa [lookFor] using h
  rw [«unpack».«visit».eq_def] at ha
  dsimp only at ha
  obtain ⟨s, u, ha, clear⟩ := ha
  obtain ⟨_, v, hv, ha⟩ := run_bind _ _ _ _ _ ha
  rw [pure_run] at ha
  cases ha
  refine ⟨nofun, ?_⟩
  have := visitArgs_all records id args 0 (by omega) s _ hv clear
  simpa using this

theorem visit_field (records : Records) (line : Int) (kind : «shapes».«Type»)
    (coercion : Option «typed».«Coercion») (record : TE) (offset : Int) (o : Option TE)
    (h : Ran (lookFor records (.«TExpr» line kind coercion (.«TField» record offset))) o) :
    (o = none ↔ records.get (ln record) = none) := by
  have ha : Ran («unpack».«visit» tys nds noPlans records
      (.«TExpr» line kind coercion (.«TField» record offset))) o := by simpa [lookFor] using h
  have ha := ha.gave
  rw [«unpack».«visit».eq_def] at ha
  dsimp only at ha
  obtain ⟨b, hb, ha⟩ := ha.bind
  have hb := Gave.lift hb
  rw [localName_is, pure_ok] at hb
  subst hb
  obtain ⟨c, hc, ha⟩ := ha.bind
  have hc := Gave.lift hc
  rw [isSome_is, pure_ok] at hc
  subst hc
  cases found : records.get (ln record) with
  | none =>
    rw [found] at ha
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at ha
    have := Gave.pure ha
    simp [← this]
  | some fields =>
    rw [found] at ha
    simp only [Option.isSome_some, if_true] at ha
    have := Gave.pure ha
    simp [← this]

/-! The claim is proved of each expression, smallest first. -/

/-- The names `one` has, and `other` has in their place: the fields of the record under names of their own. -/
def Passed (param : Text) (taken : List Text) (items : List Value) (one other : List Named) : Prop :=
  (∀ n, n ≠ param → n ∉ taken → look one n = look other n) ∧
  look one param = some (.«Group» items) ∧
  (∀ (i : Nat) (name : Text), taken[i]? = some name → look other name = items[i]?)

theorem Passed.bound {param : Text} {taken : List Text} {items : List Value} {one other : List Named}
    (h : Passed param taken items one other) (name : Text) (v : Value) (a : name ≠ param) (b : name ∉ taken) :
    Passed param taken items (one ++ [⟨name, v⟩]) (other ++ [⟨name, v⟩]) := by
  obtain ⟨same, whole, fields⟩ := h
  refine ⟨fun n c d => ?_, ?_, fun i found at_i => ?_⟩
  · rw [look_snoc, look_snoc, same n c d]
  · rw [look_snoc]
    simp [a, whole]
  · rw [look_snoc]
    have : name ≠ found := fun e => b (e ▸ List.mem_of_getElem? at_i)
    simp [this, fields i found at_i]

/-- What the claim says of an expression and what the walk makes of it. -/
def Pres (m : Meaning) (param : Text) (taken : List Text) (items : List Value) (e e' : TE) : Prop :=
  ∀ one other, Passed param taken items one other → ∀ (x : Value) (y : Option Value),
    «claims».«valueOf» m e one = some (.ok (some x)) → «claims».«valueOf» m e' other = some (.ok y) → y = some x

inductive Each (R : TE → TE → Prop) : List TE → List TE → Prop
  | nil : Each R [] []
  | cons {e e' : TE} {es es' : List TE} : R e e' → Each R es es' → Each R (e :: es) (e' :: es')

theorem values_pres (m : Meaning) (param : Text) (taken : List Text) (items : List Value) (es es' : List TE)
    (all : Each (Pres m param taken items) es es') (one other : List Named)
    (same : Passed param taken items one other) (done r : List Value) (y : Option (List Value))
    (hx : values m one es done = some (.ok (some r))) (hy : values m other es' done = some (.ok y)) :
    y = some r := by
  induction all generalizing done with
  | nil =>
    rw [values, pure_ok] at hx hy
    rw [← hy, hx]
  | @cons e e' es es' first rest ih =>
    rw [values, bind_ok] at hx hy
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    cases a with
    | none => rw [pure_ok] at hx; cases hx
    | some v =>
      have := first one other same v b ha hb
      subst this
      exact ih _ hx hy

theorem applied_pres (m : Meaning) (param : Text) (taken : List Text) (items : List Value)
    (op : «claims».«Op») (es es' : List TE) (all : Each (Pres m param taken items) es es')
    (one other : List Named) (same : Passed param taken items one other) (x : Value) (y : Option Value)
    (hx : «claims».«applied» m op es one = some (.ok (some x)))
    (hy : «claims».«applied» m op es' other = some (.ok y)) : y = some x := by
  obtain ⟨a, ha, hx⟩ := applied_ok _ _ _ _ _ hx
  obtain ⟨b, hb, hy⟩ := applied_ok _ _ _ _ _ hy
  cases a with
  | none => dsimp only at hx; rw [pure_ok] at hx; cases hx
  | some vs =>
    have := values_pres m param taken items es es' all one other same [] vs b ha hb
    subst this
    rw [hx] at hy
    cases hy
    rfl

/-- The bindings of a `TLetIn`: the same names, and none that is the record's. -/
inductive Bound (R : TE → TE → Prop) (param : Text) (taken : List Text) : List Field → List Field → Prop
  | nil : Bound R param taken [] []
  | cons {name : Text} {e e' : TE} {fs fs' : List Field} : R e e' → name ≠ param → name ∉ taken →
      Bound R param taken fs fs' →
      Bound R param taken (.«TFieldValue» name e :: fs) (.«TFieldValue» name e' :: fs')

theorem letIn_pres (m : Meaning) (param : Text) (taken : List Text) (items : List Value)
    (fs fs' : List Field) (all : Bound (Pres m param taken items) param taken fs fs') (result result' : TE)
    (last : Pres m param taken items result result') (one other : List Named)
    (same : Passed param taken items one other) (x : Value) (y : Option Value)
    (hx : letIn m fs result one = some (.ok (some x))) (hy : letIn m fs' result' other = some (.ok y)) :
    y = some x := by
  induction all generalizing one other with
  | nil => exact last one other same x y hx hy
  | @cons name e e' fs fs' first a b rest ih =>
    rw [letIn_cons, bind_ok] at hx hy
    obtain ⟨u, hu, hx⟩ := hx
    obtain ⟨v, hv, hy⟩ := hy
    cases u with
    | none => rw [pure_ok] at hx; cases hx
    | some found =>
      have := first one other same found v hu hv
      subst this
      exact ih _ _ (same.bound name found a b) hx hy
theorem all_ok {α : Type} (list : List α) (test : α → M Bool)
    (h : Trellis.all (m := M) list test = some (.ok true)) : ∀ x ∈ list, test x = some (.ok true) := by
  unfold Trellis.all at h
  induction list with
  | nil => simp
  | cons a rest ih =>
    rw [List.allM, bind_ok] at h
    obtain ⟨b, hb, h⟩ := h
    cases b with
    | false => simp [pure_ok] at h
    | true =>
      intro x hx
      cases hx with
      | head => exact hb
      | tail _ hx => exact ih h x hx

syntax "walking " ident : tactic
macro_rules
  | `(tactic| walking $records) => `(tactic| with_reducible repeat' (first
      | exact Sticky.pure _
      | exact Sticky.lift _
      | exact (walk_sticky _ (lookFor_sticky $records)).1 _
      | exact (walk_sticky _ (lookFor_sticky $records)).2.2.2.1 _
      | exact (walk_sticky _ (lookFor_sticky $records)).2.2.2.2.1 _
      | exact (walk_sticky _ (lookFor_sticky $records)).2.2.2.2.2 _
      | refine Sticky.bind ?_ (fun _ => ?_)
      | split))

theorem each_pres (m : Meaning) (param : Text) (taken : List Text) (items : List Value) (records : Records)
    (es es' : List TE) (all : All records es es')
    (smaller : ∀ c ∈ es, ∀ c', Walked records c c' → «claims».«keepsOff» c param taken = some (.ok true) →
      Pres m param taken items c c')
    (off : ∀ c ∈ es, (do pure (← «claims».«keepsOff» c param taken) : M Bool) = some (.ok true)) :
    Each (Pres m param taken items) es es' := by
  induction all with
  | nil => exact .nil
  | cons first rest ih =>
    refine .cons (smaller _ (.head _) _ first (by simpa using off _ (.head _))) (ih ?_ ?_)
    · exact fun c h => smaller c (.tail _ h)
    · exact fun c h => off c (.tail _ h)

theorem field_smaller (f : Field) (l : List Field) (h : f ∈ l) : sizeOf (fe f) < sizeOf l := by
  have := List.sizeOf_lt_of_mem h
  cases f
  simp [fe] at *
  omega

theorem fields_pres (m : Meaning) (param : Text) (taken : List Text) (items : List Value) (records : Records)
    (fs fs' : List Field) (all : AllFields records fs fs')
    (smaller : ∀ f ∈ fs, ∀ c', Walked records (fe f) c' →
      «claims».«keepsOff» (fe f) param taken = some (.ok true) → Pres m param taken items (fe f) c')
    (off : ∀ f ∈ fs, «claims».«keepsOff» (fe f) param taken = some (.ok true)) :
    Each (Pres m param taken items) (fs.map fe) (fs'.map fe) ∧ fs'.map fn = fs.map fn := by
  induction all with
  | nil => exact ⟨.nil, rfl⟩
  | cons first rest ih =>
    obtain ⟨each, names⟩ := ih (fun f h => smaller f (.tail _ h)) (fun f h => off f (.tail _ h))
    exact ⟨.cons (smaller _ (.head _) _ first (off _ (.head _))) each, by simp [fn, names]⟩

theorem bound_pres (m : Meaning) (param : Text) (taken : List Text) (items : List Value) (records : Records)
    (fs fs' : List Field) (all : AllFields records fs fs')
    (smaller : ∀ f ∈ fs, ∀ c', Walked records (fe f) c' →
      «claims».«keepsOff» (fe f) param taken = some (.ok true) → Pres m param taken items (fe f) c')
    (off : ∀ f ∈ fs, (do pure (← «claims».«bindsOff» f param taken) : M Bool) = some (.ok true)) :
    Bound (Pres m param taken items) param taken fs fs' := by
  induction all with
  | nil => exact .nil
  | @cons name e e' fs fs' first rest ih =>
    have here : «claims».«bindsOff» (.«TFieldValue» name e) param taken = some (.ok true) := by
      simpa using off _ (.head _)
    rw [«claims».«bindsOff».eq_def] at here
    simp [bind_ok, pure_ok, map_ok] at here
    split at here
    · simp [pure_ok] at here
    rename_i a
    split at here
    · simp [pure_ok] at here
    rename_i b
    exact .cons (smaller _ (.head _) _ first here) a b
      (ih (fun f h => smaller f (.tail _ h)) (fun f h => off f (.tail _ h)))

def passedName (param : Text) (field : «shapes».«Field») : Text :=
  match field with
  | .«Field» name _ => param ++ text "." ++ name

/-- One expression under another, unchanged but for what is under it. -/
theorem walk_under (records : Records) (line : Int) (kind : «shapes».«Type»)
    (coercion : Option «typed».«Coercion») (node : «typed».«TNode») (e' : TE)
    (h : Walked records (.«TExpr» line kind coercion node) e')
    (plain : ∀ record offset, node ≠ .«TField» record offset)
    (seen : ∀ o, Ran (lookFor records (.«TExpr» line kind coercion node)) o → o = none) :
    (∃ node', Ran («unpack».«walkNode» node (lookFor records)) node') ∧
      ∃ node', Gave («unpack».«walkNode» node (divert records)) node' ∧ e' = .«TExpr» line kind coercion node' := by
  obtain ⟨⟨a, ran⟩, gave⟩ := h
  constructor
  · obtain ⟨o, ho, rest⟩ := walk_ran _ (lookFor_sticky records) _ _ _ _ _ ran
    exact rest (seen o ho)
  · obtain ⟨o, ho, rest⟩ := walk_gave _ _ _ _ _ _ gave
    have found := divert_gave records _ _ _ _ _ ho
    have : o = none := by
      cases node
      case TField record offset => exact absurd rfl (plain record offset)
      all_goals exact found
    subst this
    exact rest

theorem unseen (records : Records) (line : Int) (kind : «shapes».«Type»)
    (coercion : Option «typed».«Coercion») (node : «typed».«TNode») (o : Option TE)
    (h : Ran (lookFor records (.«TExpr» line kind coercion node)) o)
    (other : match node with
      | .«TLocal» _ | .«TField» _ _ | .«TDirect» _ _ _ _ _ | .«TLambda» _ _ _ | .«TMatch» _ _ => False
      | _ => True) : o = none := by
  have ha : Ran («unpack».«visit» tys nds noPlans records (.«TExpr» line kind coercion node)) o := by
    simpa [lookFor] using h
  have ha := ha.gave
  rw [«unpack».«visit».eq_def] at ha
  dsimp only at ha
  cases node <;> dsimp only at ha other <;> first
    | exact (Gave.pure ha).symm
    | exact absurd other id

theorem keeps (m : Meaning) (param : Text) (real : param ≠ text "") (fields : List «shapes».«Field»)
    (items : List Value) (e : TE) : ∀ e', Walked (Trellis.Map.set Trellis.Map.empty param fields) e e' →
      «claims».«keepsOff» e param (fields.map (passedName param)) = some (.ok true) →
      Pres m param (fields.map (passedName param)) items e e' := by
  induction n : sizeOf e using Nat.strongRecOn generalizing e with
  | _ size ih =>
    subst n
    generalize hr : Trellis.Map.set (Trellis.Map.empty : Records) param fields = records
    have smaller : ∀ c : TE, sizeOf c < sizeOf e → ∀ c', Walked records c c' →
        «claims».«keepsOff» c param (fields.map (passedName param)) = some (.ok true) →
        Pres m param (fields.map (passedName param)) items c c' := fun c h => hr ▸ ih _ h c rfl
    clear ih
    intro e' walked off one other same x y hx hy
    obtain ⟨line, kind, coercion, node⟩ := e
    rw [«claims».«keepsOff».eq_def] at off
    rw [«claims».«valueOf».eq_def] at hx
    dsimp only at off hx
    cases node
    all_goals dsimp only at off hx
    case TInt text =>
      obtain ⟨_, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at hn
      have := Gave.pure hn
      subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      rw [hx] at hy; cases hy; rfl
    case TNum text =>
      obtain ⟨_, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at hn
      have := Gave.pure hn
      subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      rw [hx] at hy; cases hy; rfl
    case TStr text =>
      obtain ⟨_, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at hn
      have := Gave.pure hn
      subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      rw [hx] at hy; cases hy; rfl
    case TBool truth =>
      obtain ⟨_, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at hn
      have := Gave.pure hn
      subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      rw [hx] at hy; cases hy; rfl
    case TNullary tag =>
      obtain ⟨_, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at hn
      have := Gave.pure hn
      subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      rw [hx] at hy; cases hy; rfl
    case TLocal name =>
      obtain ⟨⟨a, ran⟩, gave⟩ := walked
      obtain ⟨o, ho, _⟩ := walk_ran _ (lookFor_sticky records) _ _ _ _ _ ran
      have absent := (look_local records _ _ _ _ _ ho).1
      obtain ⟨o', ho', rest⟩ := walk_gave _ _ _ _ _ _ gave
      have : o' = none := divert_gave records _ _ _ _ _ ho'
      subst this
      obtain ⟨node', hn, rfl⟩ := rest
      rw [«unpack».«walkNode».eq_def] at hn
      have := Gave.pure hn
      subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      have hx := local_ok one name _ (by simpa using hx)
      have hy := local_ok other name y (by simpa using hy)
      have a : name ≠ param := by
        intro e
        rw [← hr, records_get] at absent
        simp [e] at absent
      have b : name ∉ fields.map (passedName param) := by
        simpa [pure_ok] using off
      rw [hy, ← same.1 name a b, ← hx]
    case TField record offset =>
      obtain ⟨⟨a, ran⟩, gave⟩ := walked
      obtain ⟨o, ho, inside⟩ := walk_ran _ (lookFor_sticky records) _ _ _ _ _ ran
      have found := visit_field records _ _ _ _ _ _ ho
      obtain ⟨o', ho', rest⟩ := walk_gave _ _ _ _ _ _ gave
      have instead := divert_gave records _ _ _ _ _ ho'
      dsimp only at instead
      rw [bind_ok] at hx
      obtain ⟨u, hu, hx⟩ := hx
      rcases instead with ⟨absent, rfl⟩ | ⟨fields', name, type, got, at_offset, rfl⟩
      · obtain ⟨node1, ran⟩ := inside (found.mpr absent)
        obtain ⟨node', hn, rfl⟩ := rest
        rw [«unpack».«walkNode».eq_def] at ran hn
        dsimp only at ran hn
        have walked := walk_sticky _ (lookFor_sticky records)
        obtain ⟨_, ran, _⟩ := ran.bind (fun _ => .pure _)
        obtain ⟨record', hr', hn⟩ := hn.bind
        have := Gave.pure hn
        subst this
        rw [«claims».«valueOf».eq_def] at hy
        dsimp only at hy
        rw [bind_ok] at hy
        obtain ⟨v, hv, hy⟩ := hy
        cases u with
        | none => simp [pure_ok] at hx
        | some value =>
          have := smaller record (by simp; omega) record' ⟨⟨_, ran⟩, hr'⟩ off one other same value v hu hv
          subst this
          dsimp only at hx hy
          rw [hx] at hy; cases hy; rfl
      · have whole : ln record = param ∧ fields' = fields := by
          rw [← hr, records_get] at got
          split at got
          · exact ⟨‹_›, (Option.some.inj got).symm⟩
          · cases got
        obtain ⟨named, rfl⟩ := whole
        obtain ⟨l, k, rfl⟩ := ln_local record param named real
        dsimp only at rest
        subst rest
        rw [«claims».«valueOf».eq_def] at hu hy
        dsimp only at hu hy
        have hu := local_ok one param u (by simpa using hu)
        rw [same.2.1] at hu
        subst hu
        have hy := local_ok other _ y (by simpa using hy)
        obtain ⟨low, there⟩ := index_ok _ _ _ at_offset
        have passed : (fields'.map (passedName param))[offset.toNat]? = some (param ++ text "." ++ name) := by
          simp [there, passedName]
        rw [List.append_assoc] at passed
        rw [hy, named, same.2.2 _ _ passed]
        dsimp only at hx
        simp [low, bind_ok, pure_ok, map_ok] at hx
        split at hx
        · obtain ⟨v, hv, h⟩ := (bind_ok _ _ _).mp hx
          cases h
          exact (index_ok _ _ _ hv).2
        · simp [pure_ok] at hx
    case TNot operand =>
      obtain ⟨⟨_, ran⟩, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at ran hn
      dsimp only at ran hn
      obtain ⟨_, ran, _⟩ := ran.bind (fun _ => .pure _)
      obtain ⟨a', ha, hn⟩ := hn.bind
      have := Gave.pure hn; subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      refine applied_pres m param _ items _ [operand] [a'] (.cons ?_ .nil) one other same x y hx hy
      exact smaller operand (by simp; omega) a' ⟨⟨_, ran⟩, ha⟩ off
    case TNegate operand =>
      obtain ⟨⟨_, ran⟩, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at ran hn
      dsimp only at ran hn
      obtain ⟨_, ran, _⟩ := ran.bind (fun _ => .pure _)
      obtain ⟨a', ha, hn⟩ := hn.bind
      have := Gave.pure hn; subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      refine applied_pres m param _ items _ [operand] [a'] (.cons ?_ .nil) one other same x y hx hy
      exact smaller operand (by simp; omega) a' ⟨⟨_, ran⟩, ha⟩ off
    case TLiteral operand =>
      obtain ⟨⟨_, ran⟩, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at ran hn
      dsimp only at ran hn
      obtain ⟨_, ran, _⟩ := ran.bind (fun _ => .pure _)
      obtain ⟨a', ha, hn⟩ := hn.bind
      have := Gave.pure hn; subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      refine applied_pres m param _ items _ [operand] [a'] (.cons ?_ .nil) one other same x y hx hy
      exact smaller operand (by simp; omega) a' ⟨⟨_, ran⟩, ha⟩ off
    case TIndex list at' =>
      obtain ⟨⟨_, ran⟩, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at ran hn
      dsimp only at ran hn
      simp [bind_ok, pure_ok, map_ok] at off
      obtain ⟨_, ran1, ran⟩ := ran.bind (fun _ => by walking records)
      obtain ⟨_, ran2, _⟩ := ran.bind (fun _ => .pure _)
      obtain ⟨a', ha, hn⟩ := hn.bind
      obtain ⟨b', hb, hn⟩ := hn.bind
      have := Gave.pure hn; subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      refine applied_pres m param _ items _ [list, at'] [a', b'] (.cons ?_ (.cons ?_ .nil)) one other same x y
        hx hy
      · exact smaller list (by simp; omega) a' ⟨⟨_, ran1⟩, ha⟩ off.1
      · exact smaller at' (by simp; omega) b' ⟨⟨_, ran2⟩, hb⟩ off.2
    case TConstruct tag args =>
      obtain ⟨⟨_, ran⟩, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at ran hn
      dsimp only at ran hn
      obtain ⟨_, ran, _⟩ := ran.bind (fun _ => .pure _)
      obtain ⟨args', ha, hn⟩ := hn.bind
      have := Gave.pure hn; subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      have all := walkAll_all records args args'
        (walkAll_ran _ (lookFor_sticky records) _ ⟨_, ran⟩) ha
      refine applied_pres m param _ items _ args args' (each_pres m param _ items records args args' all
        (fun c h => smaller c ?_) (all_ok _ _ (by simpa [bind_ok, pure_ok, map_ok] using off)) ) one other same
        x y hx hy
      have := List.sizeOf_lt_of_mem h; simp; omega
    case TDirect id types args passed effects =>
      obtain ⟨⟨_, ran⟩, gave⟩ := walked
      obtain ⟨o, ho, _⟩ := walk_ran _ (lookFor_sticky records) _ _ _ _ _ ran
      have seen := (visit_call records _ _ _ _ _ _ _ _ _ ho).2
      obtain ⟨o', ho', rest⟩ := walk_gave _ _ _ _ _ _ gave
      have : o' = none := divert_gave records _ _ _ _ _ ho'
      subst this
      obtain ⟨node', hn, rfl⟩ := rest
      rw [«unpack».«walkNode».eq_def] at hn
      dsimp only at hn
      obtain ⟨args', ha, hn⟩ := hn.bind
      have := Gave.pure hn; subst this
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      have all := walkAll_all records args args' seen ha
      refine applied_pres m param _ items _ args args' (each_pres m param _ items records args args' all
        (fun c h => smaller c ?_) (all_ok _ _ (by simpa [bind_ok, pure_ok, map_ok] using off)) ) one other same
        x y hx hy
      have := List.sizeOf_lt_of_mem h; simp; omega
    case TBinary operator left right about =>
      obtain ⟨⟨_, ran⟩, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at ran hn
      dsimp only at ran hn
      simp [bind_ok, pure_ok, map_ok] at off
      obtain ⟨_, ran1, ran⟩ := ran.bind (fun _ => by walking records)
      obtain ⟨_, ran2, _⟩ := ran.bind (fun _ => .pure _)
      obtain ⟨left', ha, hn⟩ := hn.bind
      obtain ⟨right', hb, hn⟩ := hn.bind
      have := Gave.pure hn; subst this
      have pl := smaller left (by simp; omega) left' ⟨⟨_, ran1⟩, ha⟩ off.1
      have pr := smaller right (by simp; omega) right' ⟨⟨_, ran2⟩, hb⟩ off.2
      have ux := binary_is m line kind coercion operator left right about one
      have uy := binary_is m line kind coercion operator left' right' about other
      rw [«claims».«valueOf».eq_def] at ux uy
      dsimp only at ux uy
      rw [ux] at hx
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      rw [uy] at hy
      split at hx
      · rename_i short
        rw [ite_eq_left short, bind_ok] at hy
        rw [bind_ok] at hx
        obtain ⟨u, hu, hx⟩ := hx
        obtain ⟨v, hv, hy⟩ := hy
        cases u with
        | none => simp [pure_ok] at hx
        | some first =>
          have := pl one other same first v hu hv
          subst this
          simp only [bind_ok] at hx hy
          obtain ⟨t, ht, hx⟩ := hx
          obtain ⟨t', ht', hy⟩ := hy
          rw [ht] at ht'
          cases ht'
          cases t with
          | none => simp [pure_ok] at hx
          | some held =>
            dsimp only at hx hy
            split at hx
            · rename_i c
              rw [ite_eq_left c, pure_ok] at hy
              rw [pure_ok] at hx
              rw [← hy, ← hx]
            · rename_i c
              rw [ite_eq_right c] at hy
              exact pr one other same x y hx hy
      · rename_i long
        rw [ite_eq_right long] at hy
        exact applied_pres m param _ items _ [left, right] [left', right'] (.cons pl (.cons pr .nil)) one other
          same x y hx hy
    case TChoose condition yes no =>
      obtain ⟨⟨_, ran⟩, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at ran hn
      dsimp only at ran hn
      simp [bind_ok, pure_ok, map_ok] at off
      obtain ⟨_, ran1, ran⟩ := ran.bind (fun _ => by walking records)
      obtain ⟨_, ran2, ran⟩ := ran.bind (fun _ => by walking records)
      obtain ⟨_, ran3, _⟩ := ran.bind (fun _ => .pure _)
      obtain ⟨condition', ha, hn⟩ := hn.bind
      obtain ⟨yes', hb, hn⟩ := hn.bind
      obtain ⟨no', hc, hn⟩ := hn.bind
      have := Gave.pure hn; subst this
      have pc := smaller condition (by simp; omega) condition' ⟨⟨_, ran1⟩, ha⟩ off.1
      have py := smaller yes (by simp; omega) yes' ⟨⟨_, ran2⟩, hb⟩ off.2.1
      have pn := smaller no (by simp; omega) no' ⟨⟨_, ran3⟩, hc⟩ off.2.2
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      rw [bind_ok] at hx hy
      obtain ⟨u, hu, hx⟩ := hx
      obtain ⟨v, hv, hy⟩ := hy
      cases u with
      | none => simp [pure_ok] at hx
      | some found =>
        have := pc one other same found v hu hv
        subst this
        simp only [bind_ok] at hx hy
        obtain ⟨t, ht, hx⟩ := hx
        obtain ⟨t', ht', hy⟩ := hy
        rw [ht] at ht'
        cases ht'
        cases t with
        | none => simp [pure_ok] at hx
        | some held =>
          cases held
          · exact pn one other same x y hx hy
          · exact py one other same x y hx hy
    case TRecordValue spread vals layout =>
      obtain ⟨⟨_, ran⟩, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at ran hn
      dsimp only at ran hn
      obtain ⟨_, ran1, ran⟩ := ran.bind (fun _ => by walking records)
      obtain ⟨_, ran2, _⟩ := ran.bind (fun _ => .pure _)
      obtain ⟨spread', ha, hn⟩ := hn.bind
      obtain ⟨vals', hb, hn⟩ := hn.bind
      have := Gave.pure hn; subst this
      have walkedFields := walkFields_all records vals vals' ⟨_, ran2⟩ hb
      rw [bind_ok] at off
      obtain ⟨t, ht, off⟩ := off
      cases t with
      | false => simp [pure_ok] at off
      | true =>
      have offs : ∀ f ∈ vals, «claims».«keepsOff» (fe f) param (fields.map (passedName param)) = some (.ok true) := by
        intro f hf
        have := all_ok _ _ (by simpa [bind_ok, pure_ok, map_ok] using off) f hf
        simpa [fieldExpr_is] using this
      have each := fields_pres m param _ items records vals vals' walkedFields
        (fun f h => smaller (fe f) (by have := field_smaller f _ h; simp; omega)) offs
      have named := each.2
      rw [«claims».«valueOf».eq_def] at hy
      dsimp only at hy
      simp only [map_fieldExpr, map_fieldName, pure_bind] at hx hy
      rw [named] at hy
      cases spread with
      | none =>
        rw [«unpack».«walkOption».eq_def] at ha
        dsimp only at ha
        have := Gave.pure ha; subst this
        dsimp only at hx hy
        rw [bind_ok] at hx hy
        obtain ⟨u, hu, hx⟩ := hx
        obtain ⟨v, hv, hy⟩ := hy
        have hu := valuesOf_ok m _ one 0 [] u (by omega) hu
        have hv := valuesOf_ok m _ other 0 [] v (by omega) hv
        simp only [Int.toNat_zero, List.drop_zero] at hu hv
        cases u with
        | none => simp [pure_ok] at hx
        | some found =>
          have := values_pres m param _ items _ _ each.1 one other same [] found v hu hv
          subst this
          dsimp only at hx hy
          rw [hx] at hy; cases hy; rfl
      | some base =>
        rw [«unpack».«walkOption».eq_def] at ha ran1
        dsimp only at ha ran1
        obtain ⟨base', hbase, ha⟩ := ha.bind
        have := Gave.pure ha; subst this
        obtain ⟨_, ranBase, _⟩ := ran1.bind (fun _ => .pure _)
        have offBase : «claims».«keepsOff» base param (fields.map (passedName param)) = some (.ok true) := ht
        have pb := smaller base (by simp; omega) base' ⟨⟨_, ranBase⟩, hbase⟩ offBase
        dsimp only at hx hy
        exact applied_pres m param _ items _ _ _ (.cons pb each.1) one other same x y hx hy
    case TLetIn bindings result =>
      obtain ⟨⟨_, ran⟩, node', hn, rfl⟩ := walk_under records _ _ _ _ _ walked (by intros; simp)
        (fun o h => unseen records _ _ _ _ _ h trivial)
      rw [«unpack».«walkNode».eq_def] at ran hn
      dsimp only at ran hn
      obtain ⟨_, ran1, ran⟩ := ran.bind (fun _ => by walking records)
      obtain ⟨_, ran2, _⟩ := ran.bind (fun _ => .pure _)
      obtain ⟨bindings', ha, hn⟩ := hn.bind
      obtain ⟨result', hb, hn⟩ := hn.bind
      have := Gave.pure hn; subst this
      rw [bind_ok] at off
      obtain ⟨t, ht, off⟩ := off
      cases t with
      | false => simp [pure_ok] at off
      | true =>
        simp [bind_ok, pure_ok, map_ok] at off
        have walkedFields := walkFields_all records bindings bindings' ⟨_, ran1⟩ ha
        have bound := bound_pres m param _ items records bindings bindings' walkedFields
          (fun f h => smaller (fe f) (by have := field_smaller f _ h; simp; omega)) (all_ok _ _ off)
        have last := smaller result (by simp; omega) result' ⟨⟨_, ran2⟩, hb⟩ ht
        rw [«claims».«valueOf».eq_def] at hy
        dsimp only at hy
        have hx := within_ok m bindings result 0 one _ (by omega) hx
        have hy := within_ok m bindings' result' 0 other y (by omega) hy
        simp only [Int.toNat_zero, List.drop_zero] at hx hy
        exact letIn_pres m param _ items _ _ bound result result' last one other same x y hx hy
    all_goals simp [pure_ok] at hx

/-! The claim. -/

theorem look_other (env more : List Named) (wanted : Text) (h : ∀ b ∈ more, b.«name» ≠ wanted) :
    look (env ++ more) wanted = look env wanted := by
  unfold look
  rw [List.reverse_append, List.find?_append]
  have : more.reverse.find? (fun b => b.«name» == wanted) = none := by
    rw [List.find?_eq_none]
    intro b hb
    simpa using h b (List.mem_reverse.mp hb)
  simp [this]

def under (names : List Text) (items : List Value) : List Named := List.zipWith (fun n v => ⟨n, v⟩) names items

theorem under_names (names : List Text) (items : List Value) (b : Named) (h : b ∈ under names items) :
    b.«name» ∈ names := by
  unfold under at h
  induction names generalizing items with
  | nil => simp at h
  | cons n rest ih =>
    cases items with
    | nil => simp at h
    | cons v items =>
      rw [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact .head _
      · exact .tail _ (ih items h)

theorem look_under (env : List Named) (names : List Text) (items : List Value) (once : names.Nodup)
    (long : items.length = names.length) (i : Nat) (name : Text) (at_i : names[i]? = some name) :
    look (env ++ under names items) name = items[i]? := by
  induction names generalizing env items i with
  | nil => simp at at_i
  | cons n rest ih =>
    cases items with
    | nil => simp at long
    | cons v items =>
      have split : env ++ under (n :: rest) (v :: items) = (env ++ [⟨n, v⟩]) ++ under rest items := by
        simp [under]
      rw [split]
      obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at at_i ⊢
        subst at_i
        rw [look_other _ _ _ (fun b hb e => fresh (by rw [← e]; exact under_names _ _ _ hb)), look_snoc]
        simp
      | succ i =>
        simp only [List.getElem?_cons_succ] at at_i ⊢
        exact ih _ items once (by simpa using long) i at_i

theorem passedAs_is (param : Text) (f : «shapes».«Field») :
    «claims».«passedAs» param f = pure (passedName param f) := by
  cases f
  rw [«claims».«passedAs».eq_def]
  rfl

theorem passed_ok (param : Text) (fields : List «shapes».«Field») (items : List Value) (at' : Int)
    (low : 0 ≤ at') (long : items.length = fields.length) (r : List Named)
    (h : «claims».«passed» param fields items at' = some (.ok r)) :
    r = under ((fields.map (passedName param)).drop at'.toNat) (items.drop at'.toNat) := by
  induction n : fields.length - at'.toNat generalizing at' r with
  | zero =>
    rw [«claims».«passed».eq_def] at h
    have high : at' ≥ Trellis.length fields := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    subst h
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ k ih =>
    rw [«claims».«passed».eq_def] at h
    have high : ¬ at' ≥ Trellis.length fields := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have high' : ¬ at' ≥ Trellis.length items := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, high', bind_ok, pure_ok, map_ok, passedAs_is] at h
    obtain ⟨f, hf, v, hv, next, hn, rest, hr, rfl⟩ := h
    have := add_ok _ _ _ hn
    subst this
    have := ih (at' + 1) (by omega) rest hr (by omega)
    subst this
    rw [drop_of_get (fields.map (passedName param)) at'.toNat (passedName param f)
        (by simp [(index_ok _ _ _ hf).2]),
      drop_of_get items _ _ (index_ok _ _ _ hv).2, show (at' + 1).toNat = at'.toNat + 1 by omega]
    rfl

theorem distinct_ok (names : List Text) (h : «claims».«distinct» names = some (.ok true)) : names.Nodup := by
  induction names with
  | nil => exact .nil
  | cons n rest ih =>
    rw [«claims».«distinct».eq_def] at h
    simp [bind_ok, pure_ok, map_ok] at h
    split at h
    · simp [pure_ok] at h
    · exact List.nodup_cons.mpr ⟨‹_›, ih h⟩

theorem run_false (body : C Bool) (final : Empty → E (Unit × Bool × Unit) Empty Bool)
    (h : Trellis.run (handling (σ := Unit) (ε := Empty) (L := Bool × Unit) (A := Empty) (false, ()) body final)
      = some (.ok false)) : ∃ t, body ((), (false, ())) = some (.ok false, t) := by
  unfold Trellis.run handling at h
  simp only [ExceptT.run, ExceptT.mk] at h
  cases e : body ((), (false, ())) with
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

theorem Proof.«claims».«unpackingKeepsValue».holds : Claim.«claims».«unpackingKeepsValue».holds := by
  intro m expr param fields items outer h
  rw [«claims».«unpackingKeepsValue».eq_def] at h
  split at h
  · simp [pure_ok] at h
  rename_i lengths
  have lengths : items.length = fields.length := by
    unfold Trellis.length at lengths
    simp at lengths
    omega
  have each : Trellis.map (m := M) fields (fun field_ => do pure (← «claims».«passedAs» param field_)) =
      pure (fields.map (passedName param)) :=
    map_is _ _ (fun f => by simp [passedAs_is]) fields
  rw [each] at h
  simp only [pure_bind] at h
  by_cases empty : (param == text "") = true
  · simp [empty, pure_ok] at h
  have real : param ≠ text "" := by simpa using empty
  simp only [empty, Bool.false_eq_true, if_false, bind_assoc, pure_bind] at h
  rw [bind_ok] at h
  obtain ⟨once, honce, h⟩ := h
  cases once with
  | false => simp [pure_ok] at h
  | true =>
    have once := distinct_ok _ honce
    simp only [Bool.not_true, Bool.false_eq_true, if_false, pure_bind, bind_assoc] at h
    rw [bind_ok] at h
    obtain ⟨off, hoff, h⟩ := h
    cases off with
    | false => simp [pure_ok] at h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, if_false, pure_bind, bind_assoc] at h
      rw [bind_ok] at h
      obtain ⟨before, hbefore, h⟩ := h
      cases before with
      | none => simp [«claims».«isSome».eq_def, bind_ok, pure_ok] at h
      | some x =>
        have known : «claims».«isSome» (some x) = pure true := by
          rw [«claims».«isSome».eq_def]
        simp only [known, pure_bind, Bool.not_true, Bool.false_eq_true, if_false] at h
        rw [bind_ok] at h
        obtain ⟨given, hgiven, h⟩ := h
        have hgiven := passed_ok param fields items 0 (by omega) lengths _ hgiven
        simp only [Int.toNat_zero, List.drop_zero] at hgiven
        subst hgiven
        obtain ⟨t, h⟩ := run_false _ _ h
        obtain ⟨a, s1, ran, h⟩ := run_bind _ _ _ _ _ h
        obtain ⟨flag, s2, readFlag, h⟩ := run_bind _ _ _ _ _ h
        obtain ⟨u1, whole, u2⟩ := s1
        rw [read_run] at readFlag
        cases readFlag
        cases whole with
        | true =>
          simp only [if_true, pure_run] at h
          cases h
        | false =>
          simp only [Bool.false_eq_true, if_false] at h
          obtain ⟨made, s3, gave, h⟩ := run_bind _ _ _ _ _ h
          obtain ⟨y, s4, hy, h⟩ := run_bind _ _ _ _ _ h
          have hy := Gave.lift ⟨_, _, hy⟩
          have same := Gave.lift ⟨_, _, h⟩
          have V : lookFor (Trellis.Map.set Trellis.Map.empty param fields) =
              «unpack».«visit» tys nds noPlans (Trellis.Map.set Trellis.Map.empty param fields) := rfl
          have R : divert (Trellis.Map.set Trellis.Map.empty param fields) =
              «unpack».«redirected» tys noPlans (Trellis.Map.set Trellis.Map.empty param fields) := rfl
          have walked : Walked (Trellis.Map.set Trellis.Map.empty param fields) expr made :=
            ⟨⟨a, _, (u1, false, u2), by rw [V]; exact ran, rfl⟩, _, _, by rw [R]; exact gave⟩
          have relation : Passed param (fields.map (passedName param)) items
              (outer ++ [⟨param, .«Group» items⟩]) (outer ++ under (fields.map (passedName param)) items) := by
            refine ⟨fun n a b => ?_, ?_, fun i name at_i => ?_⟩
            · rw [look_snoc, look_other _ _ _ (fun c hc e => b (by rw [← e]; exact under_names _ _ _ hc))]
              simp [Ne.symm a]
            · rw [look_snoc]
              simp
            · exact look_under outer _ _ once (by simpa using lengths) i name at_i
          have := keeps m param real fields items expr made walked hoff _ _ relation x y hbefore hy
          rw [this] at same
          exact same_self _ same
