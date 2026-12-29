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

theorem letIn_append (m : Meaning) (first rest : List Field) (result : TE) (env : List Named) :
    letIn m (first ++ rest) result env = (after m first env >>= fun
      | some env' => letIn m rest result env'
      | none => pure none) := by
  induction first generalizing env with
  | nil => simp [after]
  | cons f more ih =>
    rw [List.cons_append, letIn_cons, after, bind_assoc]
    congr 1
    funext o
    cases o <;> simp [ih]

theorem after_names (m : Meaning) (bindings : List Field) (env env' : List Named)
    (h : after m bindings env = some (.ok (some env'))) :
    ∃ more, env' = env ++ more ∧ ∀ b ∈ more, b.«name» ∈ bindings.map fn := by
  induction bindings generalizing env with
  | nil =>
    rw [after, pure_ok] at h
    cases h; exact ⟨[], by simp, by simp⟩
  | cons f rest ih =>
    rw [after, bind_ok] at h
    obtain ⟨o, _, h⟩ := h
    cases o with
    | none => rw [pure_ok] at h; cases h
    | some v =>
      obtain ⟨more, same, within⟩ := ih _ h
      refine ⟨⟨fn f, v⟩ :: more, by simp [same], ?_⟩
      intro b hb
      cases hb with
      | head => simp
      | tail _ hb => exact List.mem_cons_of_mem _ (within b hb)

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

/-! What an expression reads. -/

theorem allReads_ok (es : List TE) (at' : Int) (low : 0 ≤ at') (R : List Text)
    (h : «claims».«allReads» es at' = some (.ok R)) :
    ∀ e ∈ es.drop at'.toNat, ∃ Re, «claims».«reads» e = some (.ok Re) ∧ ∀ n ∈ Re, n ∈ R := by
  induction n : es.length - at'.toNat generalizing at' R with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    rw [«claims».«allReads»] at h
    have high : ¬ at' ≥ Trellis.length es := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨e, he, Re, hRe, next, hn, R', hR', h⟩ := h
    have := add_ok _ _ _ hn
    subst this
    subst h
    rw [drop_of_get _ _ _ (index_ok _ _ _ he).2]
    intro x hx
    cases hx with
    | head => exact ⟨Re, hRe, fun n hn => List.mem_append_left _ hn⟩
    | tail _ hx =>
      rw [show at'.toNat + 1 = (at' + 1).toNat by omega] at hx
      obtain ⟨Rx, hRx, sub⟩ := ih (at' + 1) (by omega) R' hR' (by omega) x hx
      exact ⟨Rx, hRx, fun n hn => List.mem_append_right _ (sub n hn)⟩

/-! Names that stand for the same give the same. -/

/-- Looked at from anywhere its names stand for the same, `e` works out the same. -/
def Agrees (m : Meaning) (e : TE) : Prop :=
  ∀ (one other : List Named) (R : List Text) (x y : Option Value), «claims».«reads» e = some (.ok R) →
    (∀ n ∈ R, look one n = look other n) →
    «claims».«valueOf» m e one = some (.ok x) → «claims».«valueOf» m e other = some (.ok y) → x = y

def Within (es : List TE) (R : List Text) : Prop :=
  ∀ e ∈ es, ∃ Re, «claims».«reads» e = some (.ok Re) ∧ ∀ n ∈ Re, n ∈ R

theorem values_agree (m : Meaning) (es : List TE) (R : List Text) (ih : ∀ e ∈ es, Agrees m e)
    (sub : Within es R) (one other : List Named) (same : ∀ n ∈ R, look one n = look other n)
    (done : List Value) (x y : Option (List Value))
    (hx : values m one es done = some (.ok x)) (hy : values m other es done = some (.ok y)) : x = y := by
  induction es generalizing done with
  | nil =>
    rw [values, pure_ok] at hx hy
    rw [← hx, ← hy]
  | cons e es more =>
    rw [values, bind_ok] at hx hy
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    obtain ⟨Re, hRe, inside⟩ := sub e (.head _)
    have := ih e (.head _) one other Re a b hRe (fun n hn => same n (inside n hn)) ha hb
    subst this
    cases a with
    | none => rw [pure_ok] at hx hy; rw [← hx, ← hy]
    | some v => exact more (fun e h => ih e (.tail _ h)) (fun e h => sub e (.tail _ h)) _ hx hy

theorem letIn_agree (m : Meaning) (bs : List Field) (result : TE) (R Rr : List Text)
    (ih : ∀ f ∈ bs, Agrees m (fe f)) (ihr : Agrees m result)
    (sub : Within (bs.map fe) R) (hr : «claims».«reads» result = some (.ok Rr)) (inr : ∀ n ∈ Rr, n ∈ R)
    (one other : List Named) (same : ∀ n ∈ R, look one n = look other n) (x y : Option Value)
    (hx : letIn m bs result one = some (.ok x)) (hy : letIn m bs result other = some (.ok y)) : x = y := by
  induction bs generalizing one other with
  | nil => exact ihr one other Rr x y hr (fun n hn => same n (inr n hn)) hx hy
  | cons f rest more =>
    rw [letIn_cons, bind_ok] at hx hy
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    obtain ⟨Re, hRe, inside⟩ := sub (fe f) (.head _)
    have := ih f (.head _) one other Re a b hRe (fun n hn => same n (inside n hn)) ha hb
    subst this
    cases a with
    | none => rw [pure_ok] at hx hy; rw [← hx, ← hy]
    | some v =>
      refine more (fun f h => ih f (.tail _ h)) (fun e h => sub e (.tail _ h))
        (one ++ [⟨fn f, v⟩]) (other ++ [⟨fn f, v⟩]) (fun n hn => ?_) hx hy
      rw [look_snoc, look_snoc, same n hn]

theorem applied_agree (m : Meaning) (op : «claims».«Op») (es : List TE) (R : List Text)
    (ih : ∀ e ∈ es, Agrees m e) (sub : Within es R) (one other : List Named)
    (same : ∀ n ∈ R, look one n = look other n) (x y : Option Value)
    (hx : «claims».«applied» m op es one = some (.ok x))
    (hy : «claims».«applied» m op es other = some (.ok y)) : x = y := by
  obtain ⟨a, ha, hx⟩ := applied_ok _ _ _ _ _ hx
  obtain ⟨b, hb, hy⟩ := applied_ok _ _ _ _ _ hy
  have := values_agree m es R ih sub one other same [] a b ha hb
  subst this
  rw [hx] at hy
  cases hy; rfl

theorem field_smaller (f : Field) (l : List Field) (h : f ∈ l) : sizeOf (fe f) < sizeOf l := by
  have := List.sizeOf_lt_of_mem h
  cases f
  simp [fe] at *
  omega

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

theorem agrees (m : Meaning) (e : TE) : Agrees m e := by
  induction n : sizeOf e using Nat.strongRecOn generalizing e with
  | _ size ih =>
    subst n
    have smaller : ∀ e' : TE, sizeOf e' < sizeOf e → Agrees m e' := fun e' h => ih _ h e' rfl
    clear ih
    intro one other R x y hR same hx hy
    obtain ⟨line, kind, coercion, node⟩ := e
    cases node
    all_goals
      rw [«claims».«reads».eq_def] at hR
      rw [«claims».«valueOf».eq_def] at hx hy
      dsimp only at hR hx hy
    case TLocal name =>
      simp [pure_ok] at hR
      subst hR
      have hx := local_ok one name x (by simpa using hx)
      have hy := local_ok other name y (by simpa using hy)
      rw [hx, hy, same name (by simp)]
    case TInt => rw [hx] at hy; cases hy; rfl
    case TNum => rw [hx] at hy; cases hy; rfl
    case TStr => rw [hx] at hy; cases hy; rfl
    case TBool => rw [hx] at hy; cases hy; rfl
    case TNullary => rw [hx] at hy; cases hy; rfl
    case TField record offset =>
      try simp [bind_ok, pure_ok, map_ok] at hR hx hy
      refine applied_agree m _ [record] R (fun e h => smaller e ?_) (fun e h => ?_) one other same x y hx hy
      · simp at h; subst h; simp; omega
      · simp at h; subst h; exact ⟨R, hR, fun _ h => h⟩
    case TNot operand =>
      try simp [bind_ok, pure_ok, map_ok] at hR hx hy
      refine applied_agree m _ [operand] R (fun e h => smaller e ?_) (fun e h => ?_) one other same x y hx hy
      · simp at h; subst h; simp; omega
      · simp at h; subst h; exact ⟨R, hR, fun _ h => h⟩
    case TNegate operand =>
      try simp [bind_ok, pure_ok, map_ok] at hR hx hy
      refine applied_agree m _ [operand] R (fun e h => smaller e ?_) (fun e h => ?_) one other same x y hx hy
      · simp at h; subst h; simp; omega
      · simp at h; subst h; exact ⟨R, hR, fun _ h => h⟩
    case TLiteral operand =>
      try simp [bind_ok, pure_ok, map_ok] at hR hx hy
      refine applied_agree m _ [operand] R (fun e h => smaller e ?_) (fun e h => ?_) one other same x y hx hy
      · simp at h; subst h; simp; omega
      · simp at h; subst h; exact ⟨R, hR, fun _ h => h⟩
    case TIndex items at' =>
      try simp [bind_ok, pure_ok, map_ok] at hR hx hy
      obtain ⟨Ri, hi, Ra, ha, rfl⟩ := hR
      refine applied_agree m _ [items, at'] _ (fun e h => smaller e ?_) (fun e h => ?_) one other same x y hx hy
      · simp at h; rcases h with rfl | rfl <;> simp <;> omega
      · simp at h; rcases h with rfl | rfl
        · exact ⟨Ri, hi, fun _ h => List.mem_append_left _ h⟩
        · exact ⟨Ra, ha, fun _ h => List.mem_append_right _ h⟩
    case TConstruct tag args =>
      try simp [bind_ok, pure_ok, map_ok] at hR hx hy
      refine applied_agree m _ args R (fun e h => smaller e ?_) ?_ one other same x y hx hy
      · have := List.sizeOf_lt_of_mem h; simp; omega
      · exact fun e h => allReads_ok args 0 (by omega) R hR e (by simpa using h)
    case TDirect id types args passed effects =>
      try simp [bind_ok, pure_ok, map_ok] at hR hx hy
      refine applied_agree m _ args R (fun e h => smaller e ?_) ?_ one other same x y hx hy
      · have := List.sizeOf_lt_of_mem h; simp; omega
      · exact fun e h => allReads_ok args 0 (by omega) R hR e (by simpa using h)
    case TBinary operator left right about =>
      simp [bind_ok, pure_ok, map_ok] at hR
      obtain ⟨Rl, hl, Rr, hr, rfl⟩ := hR
      have sl : ∀ n ∈ Rl, look one n = look other n := fun n h => same n (List.mem_append_left _ h)
      have sr : ∀ n ∈ Rr, look one n = look other n := fun n h => same n (List.mem_append_right _ h)
      have al : Agrees m left := smaller left (by simp; omega)
      have ar : Agrees m right := smaller right (by simp; omega)
      have ux := binary_is m line kind coercion operator left right about one
      have uy := binary_is m line kind coercion operator left right about other
      rw [«claims».«valueOf».eq_def] at ux uy
      dsimp only at ux uy
      rw [ux] at hx
      rw [uy] at hy
      split at hx
      · rename_i short
        rw [ite_eq_left short, bind_ok] at hy
        rw [bind_ok] at hx
        obtain ⟨a, ha, hx⟩ := hx
        obtain ⟨b, hb, hy⟩ := hy
        have := al one other Rl a b hl sl ha hb
        subst this
        cases a with
        | none => rw [pure_ok] at hx hy; rw [← hx, ← hy]
        | some first =>
          simp only [bind_ok] at hx hy
          obtain ⟨t, ht, hx⟩ := hx
          obtain ⟨t', ht', hy⟩ := hy
          rw [ht] at ht'
          cases ht'
          cases t with
          | none => simp only [pure_ok] at hx hy; rw [← hx, ← hy]
          | some held =>
            dsimp only at hx hy
            split at hx
            · rename_i c
              rw [ite_eq_left c, pure_ok] at hy
              rw [pure_ok] at hx
              rw [← hx, ← hy]
            · rename_i c
              rw [ite_eq_right c] at hy
              exact ar one other Rr x y hr sr hx hy
      · rename_i long
        rw [ite_eq_right long] at hy
        refine applied_agree m _ [left, right] (Rl ++ Rr) (fun e h => ?_) (fun e h => ?_) one other same x y hx hy
        · simp at h; rcases h with rfl | rfl <;> assumption
        · simp at h; rcases h with rfl | rfl
          · exact ⟨Rl, hl, fun _ h => List.mem_append_left _ h⟩
          · exact ⟨Rr, hr, fun _ h => List.mem_append_right _ h⟩
    case TChoose condition yes no =>
      simp [bind_ok, pure_ok, map_ok] at hR
      obtain ⟨Rc, hc, Ry, hy', Rn, hn, rfl⟩ := hR
      rw [bind_ok] at hx hy
      obtain ⟨a, ha, hx⟩ := hx
      obtain ⟨b, hb, hy⟩ := hy
      have := smaller condition (by simp; omega) one other Rc a b hc
        (fun n h => same n (List.mem_append_left _ h)) ha hb
      subst this
      cases a with
      | none => simp only [pure_ok] at hx hy; rw [← hx, ← hy]
      | some found =>
        simp only [bind_ok] at hx hy
        obtain ⟨t, ht, hx⟩ := hx
        obtain ⟨t', ht', hy⟩ := hy
        rw [ht] at ht'
        cases ht'
        cases t with
        | none => simp only [pure_ok] at hx hy; rw [← hx, ← hy]
        | some held =>
          cases held
          · exact smaller no (by simp; omega) one other Rn x y hn
              (fun n h => same n (List.mem_append_right _ (List.mem_append_right _ h))) hx hy
          · exact smaller yes (by simp; omega) one other Ry x y hy'
              (fun n h => same n (List.mem_append_right _ (List.mem_append_left _ h))) hx hy
    case TRecordValue spread vals layout =>
      simp only [map_fieldExpr, map_fieldName, pure_bind] at hx hy hR
      have fields : ∀ e ∈ vals.map fe, Agrees m e := by
        intro e h
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
        have := field_smaller f vals hf
        exact smaller _ (by simp; omega)
      cases spread with
      | none =>
        simp [map_fieldExpr, bind_ok, pure_ok, map_ok] at hR
        exact applied_agree m _ _ R fields
          (fun e h => allReads_ok _ 0 (by omega) R hR e (by simpa using h)) one other same x y hx hy
      | some base =>
        simp [map_fieldExpr, bind_ok, pure_ok, map_ok] at hR
        obtain ⟨Rb, hb, Rv, hv, rfl⟩ := hR
        refine applied_agree m _ _ (Rb ++ Rv) (fun e h => ?_) (fun e h => ?_) one other same x y hx hy
        · simp only [List.singleton_append, List.mem_cons] at h
          rcases h with rfl | h
          · exact smaller _ (by simp; omega)
          · exact fields e h
        · simp only [List.singleton_append, List.mem_cons] at h
          rcases h with rfl | h
          · exact ⟨Rb, hb, fun _ h => List.mem_append_left _ h⟩
          · obtain ⟨Re, hRe, sub⟩ := allReads_ok _ 0 (by omega) Rv hv e (by simpa using h)
            exact ⟨Re, hRe, fun n h => List.mem_append_right _ (sub n h)⟩
    case TLetIn bindings result =>
      simp [map_fieldExpr, bind_ok, pure_ok, map_ok] at hR
      obtain ⟨Rb, hb, Rr, hr, rfl⟩ := hR
      have hx := within_ok m bindings result 0 one x (by omega) hx
      have hy := within_ok m bindings result 0 other y (by omega) hy
      simp only [Int.toNat_zero, List.drop_zero] at hx hy
      refine letIn_agree m bindings result (Rb ++ Rr) Rr (fun f h => ?_) ?_ (fun e h => ?_) hr
        (fun _ h => List.mem_append_right _ h) one other same x y hx hy
      · have := field_smaller f bindings h
        exact smaller _ (by simp; omega)
      · exact smaller _ (by simp; omega)
      · obtain ⟨Re, hRe, sub⟩ := allReads_ok _ 0 (by omega) Rb hb e (by simpa using h)
        exact ⟨Re, hRe, fun n h => List.mem_append_left _ (sub n h)⟩
    all_goals first
      | exact ((pure_ok none x).mp hx).symm.trans ((pure_ok none y).mp hy)
      | (intros; contradiction)

/-! A small body with the names of a copy works out what the body does. -/

/-- The compiler's `renamed`, on each. -/
abbrev renameAll (tag : Text) (es : List TE) : M (List TE) :=
  Trellis.map (m := M) es (fun one => do pure (← «copy».«renamed» one tag))

theorem renameAll_cons (tag : Text) (e : TE) (es es' : List TE)
    (h : renameAll tag (e :: es) = some (.ok es')) :
    ∃ b bs, «copy».«renamed» e tag = some (.ok b) ∧ renameAll tag es = some (.ok bs) ∧ es' = b :: bs := by
  unfold renameAll Trellis.map at h ⊢
  rw [List.mapM_cons] at h
  simp [bind_ok, pure_ok, map_ok] at h
  obtain ⟨b, hb, bs, hbs, h⟩ := h
  exact ⟨b, bs, hb, by simpa using hbs, h.symm⟩

/-- `e` with its names in a copy works out the same where those stand for what its own did. -/
def Renames (m : Meaning) (e : TE) : Prop :=
  ∀ (one other : List Named) (tag : Text) (e' : TE) (k : Int) (R : List Text) (x y : Option Value),
    «copy».«size» e = some (.ok (some k)) → «copy».«renamed» e tag = some (.ok e') →
    «claims».«reads» e = some (.ok R) → (∀ n ∈ R, look one (tag ++ n) = look other n) →
    «claims».«valueOf» m e' one = some (.ok x) → «claims».«valueOf» m e other = some (.ok y) → x = y

def Small (es : List TE) : Prop := ∀ e ∈ es, ∃ k, «copy».«size» e = some (.ok (some k))

theorem values_renamed (m : Meaning) (es es' : List TE) (tag : Text) (R : List Text)
    (ih : ∀ e ∈ es, Renames m e) (small : Small es) (sub : Within es R)
    (ren : renameAll tag es = some (.ok es'))
    (one other : List Named) (same : ∀ n ∈ R, look one (tag ++ n) = look other n)
    (done : List Value) (x y : Option (List Value))
    (hx : values m one es' done = some (.ok x)) (hy : values m other es done = some (.ok y)) : x = y := by
  induction es generalizing es' done with
  | nil =>
    simp [renameAll, Trellis.map, pure_ok] at ren
    subst ren
    rw [values, pure_ok] at hx hy
    rw [← hx, ← hy]
  | cons e es more =>
    obtain ⟨b, bs, hb, hbs, rfl⟩ := renameAll_cons _ _ _ _ ren
    rw [values, bind_ok] at hx hy
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨c, hc, hy⟩ := hy
    obtain ⟨Re, hRe, inside⟩ := sub e (.head _)
    obtain ⟨k, hk⟩ := small e (.head _)
    have := ih e (.head _) one other tag b k Re a c hk hb hRe (fun n hn => same n (inside n hn)) ha hc
    subst this
    cases a with
    | none => rw [pure_ok] at hx hy; rw [← hx, ← hy]
    | some v =>
      exact more bs (fun e h => ih e (.tail _ h)) (fun e h => small e (.tail _ h))
        (fun e h => sub e (.tail _ h)) hbs _ hx hy

theorem applied_renamed (m : Meaning) (op : «claims».«Op») (es es' : List TE) (tag : Text) (R : List Text)
    (ih : ∀ e ∈ es, Renames m e) (small : Small es) (sub : Within es R)
    (ren : renameAll tag es = some (.ok es'))
    (one other : List Named) (same : ∀ n ∈ R, look one (tag ++ n) = look other n) (x y : Option Value)
    (hx : «claims».«applied» m op es' one = some (.ok x))
    (hy : «claims».«applied» m op es other = some (.ok y)) : x = y := by
  obtain ⟨a, ha, hx⟩ := applied_ok _ _ _ _ _ hx
  obtain ⟨b, hb, hy⟩ := applied_ok _ _ _ _ _ hy
  have := values_renamed m es es' tag R ih small sub ren one other same [] a b ha hb
  subst this
  rw [hx] at hy
  cases hy; rfl

theorem sizes_small (es : List TE) (k : Int) (h : «copy».«sizes» es = some (.ok (some k))) : Small es := by
  rw [«copy».«sizes»] at h
  suffices ∀ (total : Option Int) (items : List TE), (Trellis.fold (m := M) items total fun total item =>
      match total with
      | some count => do
        match ← «copy».«size» item with
          | some more => do pure (some (← Trellis.add count more))
          | none => pure none
      | none => pure none) = some (.ok (some k)) → total.isSome ∧ Small items from (this _ _ h).2
  intro total items
  induction items generalizing total with
  | nil =>
    intro h
    simp [Trellis.fold, pure_ok] at h
    subst h
    exact ⟨rfl, nofun⟩
  | cons e es ih =>
    intro h
    unfold Trellis.fold at h ih
    rw [List.foldlM_cons, bind_ok] at h
    obtain ⟨next, hn, h⟩ := h
    obtain ⟨some_next, rest⟩ := ih next h
    cases total with
    | none =>
      simp only [pure_ok] at hn
      subst hn
      cases some_next
    | some count =>
      simp only [bind_ok] at hn
      obtain ⟨o, ho, hn⟩ := hn
      cases o with
      | none =>
        simp only [pure_ok] at hn
        subst hn
        cases some_next
      | some more =>
        refine ⟨rfl, fun x hx => ?_⟩
        cases hx with
        | head => exact ⟨more, ho⟩
        | tail _ hx => exact rest x hx

theorem renameAll_one (tag : Text) (a b : TE) (h : «copy».«renamed» a tag = some (.ok b)) :
    renameAll tag [a] = some (.ok [b]) := by
  unfold renameAll Trellis.map
  simp [List.mapM_cons, bind_ok, pure_ok, map_ok, h]

theorem renameAll_two (tag : Text) (a b c d : TE) (h : «copy».«renamed» a tag = some (.ok b))
    (i : «copy».«renamed» c tag = some (.ok d)) : renameAll tag [a, c] = some (.ok [b, d]) := by
  unfold renameAll Trellis.map
  simp [List.mapM_cons, bind_ok, pure_ok, map_ok, h, i]

theorem renamedField_ok (tag : Text) (f g : Field) (h : «copy».«renamedField» f tag = some (.ok g)) :
    fn g = fn f ∧ «copy».«renamed» (fe f) tag = some (.ok (fe g)) := by
  cases f
  rw [«copy».«renamedField».eq_def] at h
  simp [bind_ok, pure_ok, map_ok] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨rfl, hb⟩

theorem fields_renamed (tag : Text) (vals vals' : List Field)
    (h : Trellis.map (m := M) vals (fun one => do pure (← «copy».«renamedField» one tag)) = some (.ok vals')) :
    vals'.map fn = vals.map fn ∧ renameAll tag (vals.map fe) = some (.ok (vals'.map fe)) := by
  unfold renameAll
  unfold Trellis.map at h ⊢
  induction vals generalizing vals' with
  | nil =>
    simp [pure_ok] at h
    subst h
    exact ⟨rfl, rfl⟩
  | cons f rest ih =>
    rw [List.mapM_cons] at h
    simp [bind_ok, pure_ok, map_ok] at h
    obtain ⟨g, hg, gs, hgs, rfl⟩ := h
    obtain ⟨names, all⟩ := ih gs (by simpa using hgs)
    obtain ⟨name, value⟩ := renamedField_ok _ _ _ hg
    refine ⟨by simp [name, names], ?_⟩
    simp [List.mapM_cons, bind_ok, pure_ok, map_ok, value, all]

theorem renames (m : Meaning) (e : TE) : Renames m e := by
  induction n : sizeOf e using Nat.strongRecOn generalizing e with
  | _ size ih =>
    subst n
    have smaller : ∀ e' : TE, sizeOf e' < sizeOf e → Renames m e' := fun e' h => ih _ h e' rfl
    clear ih
    intro one other tag e' k R x y hk hn hR same hx hy
    obtain ⟨line, kind, coercion, node⟩ := e
    rw [«copy».«size».eq_def] at hk
    dsimp only at hk
    rw [«copy».«renamed».eq_def] at hn
    dsimp only at hn
    cases coercion with
    | some c => simp [bind_ok, pure_ok] at hk
    | none =>
      simp only [bind_ok, pure_ok] at hn
      obtain ⟨node', hn, rfl⟩ := hn
      cases node
      all_goals
        rw [«claims».«reads».eq_def] at hR
        rw [«claims».«valueOf».eq_def] at hy
        rw [«copy».«renamedNode».eq_def] at hn
        dsimp only at hk hn hR hy
      case TInt =>
        cases (pure_ok _ _).mp hn
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        rw [hx] at hy; cases hy; rfl
      case TNum =>
        cases (pure_ok _ _).mp hn
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        rw [hx] at hy; cases hy; rfl
      case TStr =>
        cases (pure_ok _ _).mp hn
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        rw [hx] at hy; cases hy; rfl
      case TBool =>
        cases (pure_ok _ _).mp hn
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        rw [hx] at hy; cases hy; rfl
      case TNullary =>
        cases (pure_ok _ _).mp hn
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        rw [hx] at hy; cases hy; rfl
      case TLocal name =>
        cases (pure_ok _ _).mp hn
        cases (pure_ok _ _).mp hR
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        have hx := local_ok one (tag ++ name) x (by simpa using hx)
        have hy := local_ok other name y (by simpa using hy)
        rw [hx, hy, same name (by simp)]
      case TField record offset =>
        simp [bind_ok, pure_ok, map_ok] at hn hR
        obtain ⟨b, hb, rfl⟩ := hn
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        refine applied_renamed m _ [record] [b] tag R (fun e h => smaller e ?_) (sizes_small _ _ hk)
          (fun e h => ?_) (renameAll_one _ _ _ hb) one other same x y hx hy
        · simp at h; subst h; simp; omega
        · simp at h; subst h; exact ⟨R, hR, fun _ h => h⟩
      case TNot operand =>
        simp [bind_ok, pure_ok, map_ok] at hn hR
        obtain ⟨b, hb, rfl⟩ := hn
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        refine applied_renamed m _ [operand] [b] tag R (fun e h => smaller e ?_) (sizes_small _ _ hk)
          (fun e h => ?_) (renameAll_one _ _ _ hb) one other same x y hx hy
        · simp at h; subst h; simp; omega
        · simp at h; subst h; exact ⟨R, hR, fun _ h => h⟩
      case TNegate operand =>
        simp [bind_ok, pure_ok, map_ok] at hn hR
        obtain ⟨b, hb, rfl⟩ := hn
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        refine applied_renamed m _ [operand] [b] tag R (fun e h => smaller e ?_) (sizes_small _ _ hk)
          (fun e h => ?_) (renameAll_one _ _ _ hb) one other same x y hx hy
        · simp at h; subst h; simp; omega
        · simp at h; subst h; exact ⟨R, hR, fun _ h => h⟩
      case TLiteral operand =>
        simp [bind_ok, pure_ok, map_ok] at hn hR
        obtain ⟨b, hb, rfl⟩ := hn
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        refine applied_renamed m _ [operand] [b] tag R (fun e h => smaller e ?_) (sizes_small _ _ hk)
          (fun e h => ?_) (renameAll_one _ _ _ hb) one other same x y hx hy
        · simp at h; subst h; simp; omega
        · simp at h; subst h; exact ⟨R, hR, fun _ h => h⟩
      case TIndex items at' =>
        simp [bind_ok, pure_ok, map_ok] at hn hR
        obtain ⟨b, hb, d, hd, rfl⟩ := hn
        obtain ⟨Ri, hi, Ra, ha, rfl⟩ := hR
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        refine applied_renamed m _ [items, at'] [b, d] tag (Ri ++ Ra) (fun e h => smaller e ?_)
          (sizes_small _ _ hk) (fun e h => ?_) (renameAll_two _ _ _ _ _ hb hd) one other same x y hx hy
        · simp at h; rcases h with rfl | rfl <;> simp <;> omega
        · simp at h; rcases h with rfl | rfl
          · exact ⟨Ri, hi, fun _ h => List.mem_append_left _ h⟩
          · exact ⟨Ra, ha, fun _ h => List.mem_append_right _ h⟩
      case TConstruct constructor args =>
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨args', hargs, rfl⟩ := hn
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        refine applied_renamed m _ args args' tag R (fun e h => smaller e ?_) (sizes_small _ _ hk)
          (fun e h => allReads_ok args 0 (by omega) R hR e (by simpa using h))
          (by simpa [renameAll, bind_pure] using hargs) one other same x y hx hy
        have := List.sizeOf_lt_of_mem h; simp; omega
      case TBinary operator left right about =>
        simp [bind_ok, pure_ok, map_ok] at hn hR
        obtain ⟨b, hb, d, hd, rfl⟩ := hn
        obtain ⟨Rl, hl, Rr, hr, rfl⟩ := hR
        have small := sizes_small _ _ hk
        obtain ⟨kl, hkl⟩ := small left (by simp)
        obtain ⟨kr, hkr⟩ := small right (by simp)
        have al : Renames m left := smaller left (by simp; omega)
        have ar : Renames m right := smaller right (by simp; omega)
        have sl : ∀ n ∈ Rl, look one (tag ++ n) = look other n := fun n h => same n (List.mem_append_left _ h)
        have sr : ∀ n ∈ Rr, look one (tag ++ n) = look other n := fun n h => same n (List.mem_append_right _ h)
        have ux := binary_is m line kind none operator b d about one
        have uy := binary_is m line kind none operator left right about other
        rw [«claims».«valueOf».eq_def] at uy
        dsimp only at uy
        rw [ux] at hx
        rw [uy] at hy
        split at hx
        · rename_i short
          rw [ite_eq_left short, bind_ok] at hy
          rw [bind_ok] at hx
          obtain ⟨v, hv, hx⟩ := hx
          obtain ⟨w, hw, hy⟩ := hy
          have := al one other tag b kl Rl v w hkl hb hl sl hv hw
          subst this
          cases v with
          | none => rw [pure_ok] at hx hy; rw [← hx, ← hy]
          | some first =>
            simp only [bind_ok] at hx hy
            obtain ⟨t, ht, hx⟩ := hx
            obtain ⟨t', ht', hy⟩ := hy
            rw [ht] at ht'
            cases ht'
            cases t with
            | none => simp only [pure_ok] at hx hy; rw [← hx, ← hy]
            | some held =>
              dsimp only at hx hy
              split at hx
              · rename_i c
                rw [ite_eq_left c, pure_ok] at hy
                rw [pure_ok] at hx
                rw [← hx, ← hy]
              · rename_i c
                rw [ite_eq_right c] at hy
                exact ar one other tag d kr Rr x y hkr hd hr sr hx hy
        · rename_i long
          rw [ite_eq_right long] at hy
          refine applied_renamed m _ [left, right] [b, d] tag (Rl ++ Rr) (fun e h => ?_) small
            (fun e h => ?_) (renameAll_two _ _ _ _ _ hb hd) one other same x y hx hy
          · simp at h; rcases h with rfl | rfl <;> assumption
          · simp at h; rcases h with rfl | rfl
            · exact ⟨Rl, hl, fun _ h => List.mem_append_left _ h⟩
            · exact ⟨Rr, hr, fun _ h => List.mem_append_right _ h⟩
      case TChoose condition yes no =>
        simp [bind_ok, pure_ok, map_ok] at hn hR
        obtain ⟨c', hc', y', hy', n', hn', rfl⟩ := hn
        obtain ⟨Rc, hc, Ry, hry, Rn, hrn, rfl⟩ := hR
        have small := sizes_small _ _ hk
        obtain ⟨kc, hkc⟩ := small condition (by simp)
        obtain ⟨ky, hky⟩ := small yes (by simp)
        obtain ⟨kn, hkn⟩ := small no (by simp)
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        rw [bind_ok] at hx hy
        obtain ⟨v, hv, hx⟩ := hx
        obtain ⟨w, hw, hy⟩ := hy
        have := smaller condition (by simp; omega) one other tag c' kc Rc v w hkc hc' hc
          (fun n h => same n (List.mem_append_left _ h)) hv hw
        subst this
        cases v with
        | none => simp only [pure_ok] at hx hy; rw [← hx, ← hy]
        | some found =>
          simp only [bind_ok] at hx hy
          obtain ⟨t, ht, hx⟩ := hx
          obtain ⟨t', ht', hy⟩ := hy
          rw [ht] at ht'
          cases ht'
          cases t with
          | none => simp only [pure_ok] at hx hy; rw [← hx, ← hy]
          | some held =>
            cases held
            · exact smaller no (by simp; omega) one other tag n' kn Rn x y hkn hn' hrn
                (fun n h => same n (List.mem_append_right _ (List.mem_append_right _ h))) hx hy
            · exact smaller yes (by simp; omega) one other tag y' ky Ry x y hky hy' hry
                (fun n h => same n (List.mem_append_right _ (List.mem_append_left _ h))) hx hy
      case TRecordValue spread vals layout =>
        simp only [map_fieldExpr, map_fieldName, pure_bind] at hy hR hk
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨spread', hs, vals', hv, rfl⟩ := hn
        obtain ⟨names, all⟩ := fields_renamed tag vals vals' (by simpa [bind_pure] using hv)
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        simp only [map_fieldExpr, map_fieldName, pure_bind, names] at hx
        have fields : ∀ e ∈ vals.map fe, Renames m e := by
          intro e h
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
          have := field_smaller f vals hf
          exact smaller _ (by simp; omega)
        cases spread with
        | none =>
          cases (pure_ok _ _).mp hs
          simp [map_fieldExpr, bind_ok, pure_ok, map_ok] at hR hk
          exact applied_renamed m _ _ _ tag R fields (sizes_small _ _ hk)
            (fun e h => allReads_ok _ 0 (by omega) R hR e (by simpa using h)) all one other same x y hx hy
        | some base =>
          simp [bind_ok, pure_ok, map_ok] at hs
          obtain ⟨base', hb, rfl⟩ := hs
          simp [map_fieldExpr, bind_ok, pure_ok, map_ok] at hR hk
          obtain ⟨Rb, hrb, Rv, hrv, rfl⟩ := hR
          have small := sizes_small _ _ hk
          refine applied_renamed m _ (base :: vals.map fe) (base' :: vals'.map fe) tag (Rb ++ Rv)
            (fun e h => ?_) small (fun e h => ?_) ?_ one other same x y hx hy
          · simp only [List.mem_cons] at h
            rcases h with rfl | h
            · exact smaller _ (by simp; omega)
            · exact fields e h
          · simp only [List.mem_cons] at h
            rcases h with rfl | h
            · exact ⟨Rb, hrb, fun _ h => List.mem_append_left _ h⟩
            · obtain ⟨Re, hRe, sub⟩ := allReads_ok _ 0 (by omega) Rv hrv e (by simpa using h)
              exact ⟨Re, hRe, fun n h => List.mem_append_right _ (sub n h)⟩
          · unfold renameAll Trellis.map at all ⊢
            simp [List.mapM_cons, bind_ok, pure_ok, map_ok, hb, all]
      all_goals first
        | exact absurd ((pure_ok _ _).mp hk) nofun
        | (intros; contradiction)

/-! The bindings `bound` makes give the parameters what the arguments give. -/

theorem look_other (env more : List Named) (wanted : Text) (h : ∀ b ∈ more, b.«name» ≠ wanted) :
    look (env ++ more) wanted = look env wanted := by
  unfold look
  have : more.reverse.find? (fun b => b.«name» == wanted) = none := by
    rw [List.find?_eq_none]
    intro b hb
    simpa using h b (List.mem_reverse.mp hb)
  rw [List.reverse_append, List.find?_append, this, Option.none_or]

theorem has_ok (names : List Text) (wanted : Text) (at' : Int) (low : 0 ≤ at') (b : Bool)
    (h : «claims».«has» names wanted at' = some (.ok b)) : b = true ↔ wanted ∈ names.drop at'.toNat := by
  induction n : names.length - at'.toNat generalizing at' with
  | zero =>
    rw [«claims».«has».eq_def] at h
    have high : at' ≥ Trellis.length names := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, pure_ok] at h
    rw [List.drop_eq_nil_of_le (by omega)]
    simp [← h]
  | succ k ih =>
    rw [«claims».«has».eq_def] at h
    have high : ¬ at' ≥ Trellis.length names := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨x, hx, h⟩ := h
    rw [drop_of_get _ _ _ (index_ok _ _ _ hx).2, List.mem_cons]
    split at h
    · rename_i same
      rw [pure_ok] at h
      have : x = wanted := by simpa using same
      simp [← h, this]
    · rename_i differs
      have other : wanted ≠ x := fun e => differs (by simp [e])
      simp [bind_ok, pure_ok, map_ok] at h
      obtain ⟨next, hn, h⟩ := h
      have := add_ok _ _ _ hn
      subst this
      rw [ih (at' + 1) (by omega) h (by omega), show (at' + 1).toNat = at'.toNat + 1 by omega]
      simp [other]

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

def zipped (params : List Text) (values : List Value) : List Named :=
  List.zipWith (fun p v => ⟨p, v⟩) params values

theorem named_ok (params : List Text) (vs : List Value) (at' : Int) (low : 0 ≤ at') (done ns : List Named)
    (len : vs.length = params.length)
    (h : «claims».«named» params vs at' done = some (.ok ns)) :
    ns = done ++ zipped (params.drop at'.toNat) (vs.drop at'.toNat) := by
  induction n : params.length - at'.toNat generalizing at' done with
  | zero =>
    rw [«claims».«named».eq_def] at h
    have high : at' ≥ Trellis.length params := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, pure_ok] at h
    rw [List.drop_eq_nil_of_le (show params.length ≤ at'.toNat by omega)]
    simp [zipped, ← h]
  | succ k ih =>
    rw [«claims».«named».eq_def] at h
    have high : ¬ at' ≥ Trellis.length params := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨next, hn, p, hp, v, hv, h⟩ := h
    have := add_ok _ _ _ hn
    subst this
    rw [drop_of_get _ _ _ (index_ok _ _ _ hp).2, drop_of_get _ _ _ (index_ok _ _ _ hv).2]
    have := ih (at' + 1) (by omega) _ h (by omega)
    rw [show (at' + 1).toNat = at'.toNat + 1 by omega] at this
    simp [this, zipped]

/-- The copy's names stand for what the first `count` parameters do. -/
def Bound (params : List Text) (tag : Text) (count : Nat) (env : List Named) (vs : List Value) : Prop :=
  vs.length = count ∧ ∀ p ∈ params.take count, look env (tag ++ p) = look (zipped (params.take count) vs) p

theorem bound_step (params : List Text) (tag : Text) (count : Nat) (env : List Named) (vs : List Value)
    (p : Text) (v : Value) (got : params[count]? = some p) (h : Bound params tag count env vs) :
    Bound params tag (count + 1) (env ++ [⟨tag ++ p, v⟩]) (vs ++ [v]) := by
  obtain ⟨len, same⟩ := h
  have small : count < params.length := (List.getElem?_eq_some_iff.mp got).1
  have taken : params.take (count + 1) = params.take count ++ [p] := by
    rw [List.take_add_one, got]; rfl
  have zip : zipped (params.take count ++ [p]) (vs ++ [v]) = zipped (params.take count) vs ++ [⟨p, v⟩] := by
    unfold zipped
    rw [List.zipWith_append (by rw [List.length_take]; omega)]
    rfl
  refine ⟨by simp [len], fun q hq => ?_⟩
  rw [taken] at hq ⊢
  rw [zip, look_snoc, look_snoc]
  have eq : (tag ++ p == tag ++ q) = (p == q) := by
    rw [Bool.eq_iff_iff]; simp
  simp only [eq]
  by_cases h : (p == q) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ite_false]
    rcases List.mem_append.mp hq with hq | hq
    · exact same q hq
    · exact absurd (by simp at hq; simp [hq]) h

theorem newNames_ok (args : List TE) (copies earlier : List Text) (at' : Int) (low : 0 ≤ at')
    (small : at' < Trellis.length args)
    (h : «claims».«newNames» args copies earlier at' = some (.ok true)) :
    ∃ a R B, args[at'.toNat]? = some a ∧ «claims».«reads» a = some (.ok R) ∧
      (∀ n ∈ R, n ∉ copies ∧ n ∉ earlier) ∧ «claims».«binds» a = some (.ok B) ∧ (∀ n ∈ B, n ∉ copies) ∧
      «claims».«newNames» args copies (earlier ++ B) (at' + 1) = some (.ok true) := by
  rw [«claims».«newNames».eq_def] at h
  have high : ¬ at' ≥ Trellis.length args := by omega
  simp [high, bind_ok, pure_ok, map_ok] at h
  obtain ⟨a, ha, R, hR, a', ha', B, hB, hread, hmade, next, hn, h⟩ := h
  rw [ha] at ha'
  cases ha'
  have := add_ok _ _ _ hn
  subst this
  refine ⟨a, R, B, (index_ok _ _ _ ha).2, hR, fun n hn => ?_, hB, fun n hn => ?_, h⟩
  · have t := all_ok _ _ hread n hn
    simp [bind_ok, pure_ok, map_ok] at t
    have c_is := has_ok _ _ 0 (by omega) false t.1
    have e_is := has_ok _ _ 0 (by omega) false t.2
    simp at c_is e_is
    exact ⟨c_is, e_is⟩
  · have t := all_ok _ _ hmade n hn
    simp [bind_ok, pure_ok, map_ok] at t
    have c_is := has_ok _ _ 0 (by omega) false t
    simpa using c_is

theorem binds_letIn (line : Int) (kind : «shapes».«Type») (coercion : Option «typed».«Coercion»)
    (inner : List Field) (result : TE) :
    «claims».«binds» (.«TExpr» line kind coercion (.«TLetIn» inner result)) = some (.ok (inner.map fn)) := by
  rw [«claims».«binds».eq_def]
  dsimp only
  rw [map_fieldName]
  rfl

/-- The argument at `at'` is bound either as it is, or, if it is a copy, after that copy's bindings. -/
theorem bound_at (params : List Text) (args : List TE) (tag : Text) (at' : Int) (done bs : List Field)
    (high : ¬ at' ≥ Trellis.length params)
    (h : «copy».«bound» params args tag at' done = some (.ok bs)) :
    ∃ p a, params[at'.toNat]? = some p ∧ args[at'.toNat]? = some a ∧
      ((∃ line kind inner result, a = .«TExpr» line kind none (.«TLetIn» inner result) ∧
          «copy».«bound» params args tag (at' + 1) (done ++ inner ++ [.«TFieldValue» (tag ++ p) result]) =
            some (.ok bs)) ∨
        «copy».«bound» params args tag (at' + 1) (done ++ [.«TFieldValue» (tag ++ p) a]) = some (.ok bs)) := by
  rw [«copy».«bound».eq_def] at h
  simp [high, bind_ok, pure_ok, map_ok] at h
  obtain ⟨p, hp, a, ha, next, hnext, i, hi, h⟩ := h
  have := add_ok _ _ _ hi
  subst this
  refine ⟨p, a, (index_ok _ _ _ hp).2, (index_ok _ _ _ ha).2, ?_⟩
  obtain ⟨line, kind, coercion, node⟩ := a
  dsimp only at hnext
  have plain : (fun a => done ++ [«typed».«TFieldValue».«TFieldValue» (tag ++ p) a]) <$> Trellis.index args at' = some (.ok next) →
      next = done ++ [.«TFieldValue» (tag ++ p) (.«TExpr» line kind coercion node)] := by
    intro hx
    rw [map_ok] at hx
    obtain ⟨a', ha', rfl⟩ := hx
    rw [ha] at ha'
    cases ha'
    rfl
  cases node
  case TLetIn inner result =>
    cases coercion with
    | none =>
      cases (pure_ok _ _).mp (by simpa [bind_pure] using hnext)
      exact Or.inl ⟨line, kind, inner, result, rfl, by simpa using h⟩
    | some c =>
      have := plain (by simpa [bind_pure] using hnext)
      subst this
      exact Or.inr h
  all_goals
    have := plain (by simpa [bind_pure] using hnext)
    subst this
    exact Or.inr h

theorem args_bound (m : Meaning) (params : List Text) (args : List TE) (tag : Text) (outer : List Named)
    (result : TE) (lengths : args.length = params.length) :
    ∀ (left : Nat) (at' : Int) (done bs : List Field) (earlier : List Text), 0 ≤ at' →
      params.length - at'.toNat = left → at'.toNat ≤ params.length →
      «copy».«bound» params args tag at' done = some (.ok bs) →
      «claims».«newNames» args (params.map (tag ++ ·)) earlier at' = some (.ok true) →
      ∃ tail, bs = done ++ tail ∧
        ∀ (env : List Named) (vs : List Value) (o : Option (List Value)) (c : Option Value),
          Bound params tag at'.toNat env vs →
          (∀ n, n ∉ params.map (tag ++ ·) → n ∉ earlier → look env n = look outer n) →
          letIn m tail result env = some (.ok c) →
          values m outer (args.drop at'.toNat) vs = some (.ok o) →
          (o = none ∧ c = none) ∨
            ∃ all env', o = some all ∧ «claims».«valueOf» m result env' = some (.ok c) ∧
              Bound params tag params.length env' all := by
  intro left
  induction left with
  | zero =>
    intro at' done bs earlier low count within hb _
    have here : at'.toNat = params.length := by omega
    rw [«copy».«bound».eq_def] at hb
    have high : at' ≥ Trellis.length params := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, pure_ok] at hb
    refine ⟨[], by simp [hb], fun env vs o c inv _ hc ho => ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), values, pure_ok] at ho
    exact Or.inr ⟨vs, env, ho.symm, hc, here ▸ inv⟩
  | succ k ih =>
    intro at' done bs earlier low count within hb hnew
    have high : ¬ at' ≥ Trellis.length params := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have small : at' < Trellis.length args := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    obtain ⟨p, a, hp, ha, shape⟩ := bound_at params args tag at' done bs high hb
    obtain ⟨a', R, B, ha', hR, fresh, hB, made, rest⟩ := newNames_ok _ _ _ _ low small hnew
    rw [ha] at ha'
    cases ha'
    have next : (at' + 1).toNat = at'.toNat + 1 := by omega
    -- a name of the copy is none that an argument makes
    have apart : ∀ (more : List Named), (∀ b ∈ more, b.«name» ∈ B) →
        ∀ n ∈ params.map (tag ++ ·), ∀ b ∈ more, b.«name» ≠ n :=
      fun more h n hn b hb same => made _ (h b hb) (same ▸ hn)
    have copies : ∀ q ∈ params.take (at'.toNat + 1), tag ++ q ∈ params.map (tag ++ ·) :=
      fun q hq => List.mem_map_of_mem (List.mem_of_mem_take hq)
    rcases shape with ⟨line, kind, inner, last, rfl, hb⟩ | hb
    · obtain ⟨tail, rfl, after_all⟩ := ih (at' + 1) _ bs (earlier ++ B) (by omega) (by omega) (by omega) hb rest
      refine ⟨inner ++ .«TFieldValue» (tag ++ p) last :: tail, by simp, fun env vs o c inv same hc ho => ?_⟩
      have B_is : B = inner.map fn := by
        rw [binds_letIn] at hB
        cases hB; rfl
      rw [drop_of_get _ _ _ ha, values, bind_ok] at ho
      obtain ⟨oa, hoa, ho⟩ := ho
      -- what the argument works out on its own
      have alone : letIn m inner last outer = some (.ok oa) := by
        rw [«claims».«valueOf».eq_def] at hoa
        dsimp only at hoa
        have := within_ok m inner last 0 outer oa (by omega) hoa
        simpa using this
      rw [«claims».«reads».eq_def] at hR
      dsimp only at hR
      simp [map_fieldExpr, bind_ok, pure_ok, map_ok] at hR
      obtain ⟨Ri, hi, Rl, hl, rfl⟩ := hR
      have agreeing : ∀ x, letIn m inner last env = some (.ok x) → x = oa := by
        intro x hx
        refine letIn_agree m inner last (Ri ++ Rl) Rl (fun f _ => agrees m _) (agrees m _)
          (fun e he => ?_) hl (fun _ h => List.mem_append_right _ h) env outer
          (fun n hn => same n (fresh n hn).1 (fresh n hn).2) x oa hx alone
        obtain ⟨Re, hRe, sub⟩ := allReads_ok _ 0 (by omega) Ri hi e (by simpa using he)
        exact ⟨Re, hRe, fun n h => List.mem_append_left _ (sub n h)⟩
      rw [letIn_append, bind_ok] at hc
      obtain ⟨mid, hmid, hc⟩ := hc
      cases mid with
      | none =>
        rw [pure_ok] at hc
        have : letIn m inner last env = some (.ok none) := by
          unfold letIn; rw [hmid]; rfl
        have := agreeing _ this
        subst this
        rw [pure_ok] at ho
        exact Or.inl ⟨ho.symm, hc.symm⟩
      | some env' =>
        dsimp only at hc
        rw [letIn_cons, bind_ok] at hc
        obtain ⟨va, hva, hc⟩ := hc
        have : letIn m inner last env = some (.ok va) := by
          unfold letIn; rw [hmid]; exact hva
        have := agreeing _ this
        subst this
        cases va with
        | none =>
          rw [pure_ok] at hc ho
          exact Or.inl ⟨ho.symm, hc.symm⟩
        | some v =>
          dsimp only [fn] at hc ho
          obtain ⟨more, rfl, names⟩ := after_names m inner env env' hmid
          rw [← B_is] at names
          have inv' : Bound params tag at'.toNat (env ++ more) vs :=
            ⟨inv.1, fun q hq => by
              rw [look_other _ _ _ (apart more names _ (copies q
                (List.take_subset_take_left _ (Nat.le_succ _) hq)))]
              exact inv.2 q hq⟩
          have inv'' := bound_step params tag _ _ _ p v hp inv'
          rw [← next] at inv''
          refine after_all _ _ o c inv'' (fun n notCopy notEarlier => ?_) hc ?_
          · rw [look_other (env ++ more), look_other env more, same n notCopy]
            · exact fun h => notEarlier (List.mem_append_left _ h)
            · exact fun b hb h => notEarlier (List.mem_append_right _ (h ▸ names b hb))
            · intro b hb h
              simp at hb
              subst hb
              exact notCopy (h ▸ List.mem_map_of_mem (List.mem_of_getElem? hp))
          · rwa [next]
    · obtain ⟨tail, rfl, after_all⟩ := ih (at' + 1) _ bs (earlier ++ B) (by omega) (by omega) (by omega) hb rest
      refine ⟨.«TFieldValue» (tag ++ p) a :: tail, by simp, fun env vs o c inv same hc ho => ?_⟩
      rw [drop_of_get _ _ _ ha, values, bind_ok] at ho
      obtain ⟨oa, hoa, ho⟩ := ho
      rw [letIn_cons, bind_ok] at hc
      obtain ⟨va, hva, hc⟩ := hc
      dsimp only [fe, fn] at hva hc
      have := agrees m a env outer R va oa hR
        (fun n hn => same n (fresh n hn).1 (fresh n hn).2) hva hoa
      subst this
      cases va with
      | none =>
        rw [pure_ok] at hc ho
        exact Or.inl ⟨ho.symm, hc.symm⟩
      | some v =>
        dsimp only at hc ho
        have inv' := bound_step params tag _ _ _ p v hp inv
        rw [← next] at inv'
        refine after_all _ _ o c inv' (fun n notCopy notEarlier => ?_) hc ?_
        · rw [look_other env, same n notCopy]
          · exact fun h => notEarlier (List.mem_append_left _ h)
          · intro b hb h
            simp at hb
            subst hb
            exact notCopy (h ▸ List.mem_map_of_mem (List.mem_of_getElem? hp))
        · rwa [next]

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

/-! The claim. -/

theorem Proof.«claims».«copyingKeepsValue».holds : Claim.«claims».«copyingKeepsValue».holds := by
  intro meaning params args body tag outer h
  rw [«claims».«copyingKeepsValue».eq_def] at h
  -- each thing assumed of the input holds, or the claim is `true`
  split at h
  · simp [pure_ok] at h
  rename_i lengths
  have lengths : args.length = params.length := by
    unfold Trellis.length at lengths
    simp only [Int.ofNat_eq_natCast, bne_iff_ne, ne_eq, Decidable.not_not] at lengths
    omega
  rw [bind_ok] at h
  obtain ⟨small, hsmall, h⟩ := h
  cases small with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  rw [bind_ok] at h
  obtain ⟨R, hR, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨only, honly, h⟩ := h
  cases only with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  rw [map_is _ (tag ++ ·) (fun _ => rfl), pure_bind, bind_ok] at h
  obtain ⟨new, hnew, h⟩ := h
  cases new with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_ok, pure_ok] at h
  obtain ⟨o, ho, called, hcalled, _, rfl, bindings, hb, renamedBody, hr, worked, hw, _, rfl, hsame⟩ := h
  -- so the two work out the same, and a value is the same as itself
  suffices worked = called by
    subst this
    exact same_self _ hsame
  -- the body is small, and reads only parameters
  have size : ∃ k, «copy».«size» body = some (.ok (some k)) := by
    rw [«claims».«isSmall».eq_def] at hsmall
    simp [bind_ok, pure_ok, map_ok] at hsmall
    obtain ⟨size, hsize, hsmall⟩ := hsmall
    cases size with
    | none => simp [pure_ok] at hsmall
    | some k => exact ⟨k, hsize⟩
  obtain ⟨k, hk⟩ := size
  have params_read : ∀ n ∈ R, n ∈ params := by
    intro n hn
    have := has_ok params n 0 (by omega) true (all_ok _ _ honly n hn)
    simpa using this
  -- what the bindings give the parameters
  have values' := valuesOf_ok meaning args outer 0 [] o (by omega) ho
  have within' := within_ok meaning bindings renamedBody 0 outer worked (by omega) hw
  simp only [Int.toNat_zero, List.drop_zero] at values' within'
  obtain ⟨tail, rfl, bound⟩ := args_bound meaning params args tag outer renamedBody lengths
    params.length 0 [] bindings [] (by omega) (by simp) (by simp) hb hnew
  rcases bound outer [] o worked ⟨rfl, by simp [zipped]⟩ (fun _ _ _ => rfl)
    (by simpa using within') (by simpa using values') with ⟨rfl, rfl⟩ | ⟨all, env, rfl, hbody, len, same⟩
  · rw [pure_ok] at hcalled
    exact hcalled
  · rw [bind_ok] at hcalled
    obtain ⟨names, hnames, hcalled⟩ := hcalled
    have := named_ok params all 0 (by omega) [] names len hnames
    simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at this
    subst this
    refine renames meaning body env (zipped params all) tag renamedBody k R worked called hk hr hR
      (fun n hn => ?_) hbody hcalled
    have := same n (by rw [List.take_length]; exact params_read n hn)
    rwa [List.take_length] at this
