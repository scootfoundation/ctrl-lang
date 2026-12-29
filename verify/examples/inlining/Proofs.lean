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
      try simp [bind_ok, pure_ok, map_ok] at hR
      rw [bind_ok] at hx hy
      obtain ⟨u, hu, hx⟩ := hx
      obtain ⟨v, hv, hy⟩ := hy
      have := smaller record (by simp; omega) one other R u v hR same hu hv
      subst this
      rw [hx] at hy; cases hy; rfl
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
        dsimp only at hx hy
        rw [bind_ok] at hx hy
        obtain ⟨u, hu, hx⟩ := hx
        obtain ⟨v, hv, hy⟩ := hy
        have := values_agree m _ R fields
          (fun e h => allReads_ok _ 0 (by omega) R hR e (by simpa using h)) one other same [] u v
          (by simpa using valuesOf_ok m _ one 0 [] u (by omega) hu)
          (by simpa using valuesOf_ok m _ other 0 [] v (by omega) hv)
        subst this
        rw [hx] at hy; cases hy; rfl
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
        rw [bind_ok] at hx hy
        obtain ⟨u, hu, hx⟩ := hx
        obtain ⟨v, hv, hy⟩ := hy
        obtain ⟨kr, hkr⟩ := sizes_small _ _ hk record (by simp)
        have := smaller record (by simp; omega) one other tag b kr R u v hkr hb hR same hu hv
        subst this
        rw [hx] at hy; cases hy; rfl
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
          dsimp only at hx hy
          rw [bind_ok] at hx hy
          obtain ⟨u, hu, hx⟩ := hx
          obtain ⟨v, hv, hy⟩ := hy
          have := values_renamed m _ _ tag R fields (sizes_small _ _ hk)
            (fun e h => allReads_ok _ 0 (by omega) R hR e (by simpa using h)) all one other same [] u v
            (by simpa using valuesOf_ok m _ one 0 [] u (by omega) hu)
            (by simpa using valuesOf_ok m _ other 0 [] v (by omega) hv)
          subst this
          rw [hx] at hy; cases hy; rfl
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

/-! A record taken apart. -/

theorem matches_prefix (part rest : Text) (done : Int) (low : 0 ≤ done) (b : Bool)
    (h : «standard/string».«matchesAt» (part ++ rest) part 0 done = some (.ok b)) : b = true := by
  induction n : part.length - done.toNat generalizing done with
  | zero =>
    rw [«standard/string».«matchesAt».eq_def] at h
    by_cases whole : done = Trellis.length part
    · simp [whole, pure_ok] at h
      exact h
    · have beyond : ¬ done.toNat < part.length := by omega
      unfold Trellis.length at whole
      simp only [Int.ofNat_eq_natCast] at whole
      have : ¬ done = Trellis.length part := by unfold Trellis.length; simpa using whole
      simp [this, bind_ok, pure_ok, map_ok] at h
      obtain ⟨_, _, _, _, y, hy, _⟩ := h
      unfold Trellis.byteAt at hy
      rw [bind_ok] at hy
      obtain ⟨d, hd, _⟩ := hy
      exact absurd (List.getElem?_eq_some_iff.mp (index_ok _ _ _ hd).2).1 beyond
  | succ k ih =>
    rw [«standard/string».«matchesAt».eq_def] at h
    have inside : done.toNat < part.length := by omega
    have whole : ¬ done = Trellis.length part := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [whole, bind_ok, pure_ok, map_ok] at h
    obtain ⟨at', ha, x, hx, y, hy, h⟩ := h
    have := add_ok _ _ _ ha
    subst this
    simp only [Int.zero_add] at hx
    have same : x = y := by
      unfold Trellis.byteAt at hx hy
      rw [bind_ok] at hx hy
      obtain ⟨c, hc, hx⟩ := hx
      obtain ⟨d, hd, hy⟩ := hy
      have c_is := (index_ok _ _ _ hc).2
      have d_is := (index_ok _ _ _ hd).2
      rw [List.getElem?_append_left inside] at c_is
      rw [c_is] at d_is
      cases d_is
      rw [pure_ok] at hx hy
      rw [← hx, ← hy]
    simp [same, bind_ok, pure_ok, map_ok] at h
    obtain ⟨next, hn, h⟩ := h
    have := add_ok _ _ _ hn
    subst this
    exact ih (done + 1) (by omega) h (by omega)

/-- A name that `name.` begins is not passed over. -/
theorem prefixed_starts (part rest : Text) (b : Bool)
    (h : «standard/string».«startsWith» (part ++ rest) part = some (.ok b)) : b = true := by
  rw [«standard/string».«startsWith».eq_def] at h
  have short : Trellis.length part ≤ Trellis.length (part ++ rest) := by
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast, List.length_append]; omega
  simp [short, bind_ok, pure_ok, map_ok] at h
  exact matches_prefix part rest 0 (by omega) b h

/-- No name in the list is a field of `name`. -/
def NoField (name : Text) (list : List Text) : Prop := ∀ rest, name ++ text "." ++ rest ∉ list

theorem noField_of (name : Text) (list : List Text)
    (h : ∀ x ∈ list, (not <$> «standard/string».«startsWith» x (name ++ text ".")) = some (.ok true)) :
    NoField name list := by
  intro rest inside
  have := h _ inside
  rw [map_ok] at this
  obtain ⟨b, hb, no⟩ := this
  have := prefixed_starts _ _ _ hb
  subst this
  cases no

theorem noField_append (name : Text) (a b : List Text) (h : NoField name (a ++ b)) :
    NoField name a ∧ NoField name b :=
  ⟨fun r x => h r (List.mem_append_left _ x), fun r x => h r (List.mem_append_right _ x)⟩

theorem noField_within (name : Text) (a b : List Text) (h : NoField name b) (sub : ∀ x ∈ a, x ∈ b) :
    NoField name a := fun r x => h r (sub _ x)

/-- After `name` is taken apart: `name` stands for the record, or each `name.field` for its field, and
every other name stands for what it did. -/
def Apart (name : Text) (layout : List Text) (items : List Value) (whole parts : List Named) : Prop :=
  look whole name = some (.«Group» items) ∧
  (∀ (i : Nat) (field : Text) (v : Value), layout[i]? = some field → items[i]? = some v →
    look parts (name ++ text "." ++ field) = some v) ∧
  items.length = layout.length ∧
  (∀ other, other ≠ name → (∀ rest, name ++ text "." ++ rest ≠ other) → look parts other = look whole other)

theorem apart_snoc (name : Text) (layout : List Text) (items : List Value) (whole parts : List Named)
    (h : Apart name layout items whole parts) (b : Named) (other : b.«name» ≠ name)
    (field : ∀ rest, name ++ text "." ++ rest ≠ b.«name») :
    Apart name layout items (whole ++ [b]) (parts ++ [b]) := by
  obtain ⟨w, p, l, o⟩ := h
  refine ⟨?_, fun i f v hf hv => ?_, l, fun x hx hf => ?_⟩
  · rw [look_snoc, ite_eq_right (by simpa using other)]; exact w
  · rw [look_snoc, ite_eq_right (by simpa using fun e : b.«name» = _ => field f (by simpa [List.append_assoc] using e.symm))]; exact p i f v hf hv
  · rw [look_snoc, look_snoc, o x hx hf]

theorem allInside_ok (es : List TE) (at' : Int) (low : 0 ≤ at') (I : List Text)
    (h : «claims».«allInside» es at' = some (.ok I)) :
    ∀ e ∈ es.drop at'.toNat, ∃ Ie, «claims».«inside» e = some (.ok Ie) ∧ ∀ n ∈ Ie, n ∈ I := by
  induction n : es.length - at'.toNat generalizing at' I with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    rw [«claims».«allInside».eq_def] at h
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

theorem allUnderCalls_ok (es : List TE) (at' : Int) (low : 0 ≤ at') (U : List Text)
    (h : «claims».«allUnderCalls» es at' = some (.ok U)) :
    ∀ e ∈ es.drop at'.toNat, ∃ Ue, «claims».«underCalls» e = some (.ok Ue) ∧ ∀ n ∈ Ue, n ∈ U := by
  induction n : es.length - at'.toNat generalizing at' U with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    rw [«claims».«allUnderCalls».eq_def] at h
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

/-- What is asked of an expression whose reads of `name` are to become reads of its fields. -/
structure Fine (name : Text) (e : TE) : Prop where
  reads : ∃ R, «claims».«reads» e = some (.ok R) ∧ NoField name R
  inside : ∃ I, «claims».«inside» e = some (.ok I) ∧ NoField name I ∧ name ∉ I
  calls : ∃ U, «claims».«underCalls» e = some (.ok U) ∧ name ∉ U
  only : «copy».«onlyRead» e name = some (.ok true)

/-- What an expression made of `es` asks of them. -/
theorem fine_parts (name : Text) (es : List TE) (R I U : List Text)
    (reads : ∀ e ∈ es, ∃ Re, «claims».«reads» e = some (.ok Re) ∧ ∀ n ∈ Re, n ∈ R)
    (noR : NoField name R)
    (hI : «claims».«allInside» es 0 = some (.ok I)) (noI : NoField name I) (notI : name ∉ I)
    (hU : «claims».«allUnderCalls» es 0 = some (.ok U)) (notU : name ∉ U)
    (only : ∀ e ∈ es, «copy».«onlyRead» e name = some (.ok true)) : ∀ e ∈ es, Fine name e := by
  intro e he
  obtain ⟨Re, hRe, sR⟩ := reads e he
  obtain ⟨Ie, hIe, sI⟩ := allInside_ok es 0 (by omega) I hI e (by simpa using he)
  obtain ⟨Ue, hUe, sU⟩ := allUnderCalls_ok es 0 (by omega) U hU e (by simpa using he)
  exact ⟨⟨Re, hRe, noField_within _ _ _ noR sR⟩,
    ⟨Ie, hIe, noField_within _ _ _ noI sI, fun h => notI (sI _ h)⟩,
    ⟨Ue, hUe, fun h => notU (sU _ h)⟩, only e he⟩

/-- What does not mention `name` works out the same. -/
theorem agree_apart (m : Meaning) (name : Text) (layout : List Text) (items : List Value)
    (e : TE) (whole parts : List Named) (R : List Text) (x y : Option Value)
    (h : Apart name layout items whole parts) (hR : «claims».«reads» e = some (.ok R))
    (no : NoField name R) (unread : name ∉ R)
    (hx : «claims».«valueOf» m e whole = some (.ok x)) (hy : «claims».«valueOf» m e parts = some (.ok y)) :
    x = y :=
  agrees m e whole parts R x y hR (fun n hn => (h.2.2.2 n (fun c => unread (c ▸ hn))
    (fun r c => no r (c ▸ hn))).symm) hx hy

theorem and_ok (first second : M Bool)
    (h : (first >>= fun b => if b = true then second else pure false) = some (.ok true)) :
    first = some (.ok true) ∧ second = some (.ok true) := by
  rw [bind_ok] at h
  obtain ⟨b, hb, h⟩ := h
  cases b with
  | false => simp [pure_ok] at h
  | true => exact ⟨hb, by simpa using h⟩

/-- `e` with its reads of `name` made reads of its fields works out what `e` did. -/
def Takes (m : Meaning) (name : Text) (layout : List Text) (items : List Value) (e : TE) : Prop :=
  ∀ (whole parts : List Named) (e' : TE) (x y : Option Value),
    Apart name layout items whole parts → Fine name e →
    «copy».«reads» e name layout = some (.ok e') →
    «claims».«valueOf» m e whole = some (.ok x) → «claims».«valueOf» m e' parts = some (.ok y) → x = y

abbrev takeAll (name : Text) (layout : List Text) (es : List TE) : M (List TE) :=
  Trellis.map (m := M) es (fun one => do pure (← «copy».«reads» one name layout))

theorem takeAll_cons (name : Text) (layout : List Text) (e : TE) (es es' : List TE)
    (h : takeAll name layout (e :: es) = some (.ok es')) :
    ∃ b bs, «copy».«reads» e name layout = some (.ok b) ∧ takeAll name layout es = some (.ok bs) ∧
      es' = b :: bs := by
  unfold takeAll Trellis.map at h ⊢
  rw [List.mapM_cons] at h
  simp [bind_ok, pure_ok, map_ok] at h
  obtain ⟨b, hb, bs, hbs, h⟩ := h
  exact ⟨b, bs, hb, by simpa using hbs, h.symm⟩

theorem takeAll_one (name : Text) (layout : List Text) (a b : TE)
    (h : «copy».«reads» a name layout = some (.ok b)) : takeAll name layout [a] = some (.ok [b]) := by
  unfold takeAll Trellis.map
  simp [List.mapM_cons, bind_ok, pure_ok, map_ok, h]

theorem takeAll_two (name : Text) (layout : List Text) (a b c d : TE)
    (h : «copy».«reads» a name layout = some (.ok b)) (i : «copy».«reads» c name layout = some (.ok d)) :
    takeAll name layout [a, c] = some (.ok [b, d]) := by
  unfold takeAll Trellis.map
  simp [List.mapM_cons, bind_ok, pure_ok, map_ok, h, i]

theorem values_take (m : Meaning) (name : Text) (layout : List Text) (items : List Value)
    (es es' : List TE) (ih : ∀ e ∈ es, Takes m name layout items e) (fine : ∀ e ∈ es, Fine name e)
    (taking : takeAll name layout es = some (.ok es'))
    (whole parts : List Named) (rel : Apart name layout items whole parts)
    (done : List Value) (x y : Option (List Value))
    (hx : values m whole es done = some (.ok x)) (hy : values m parts es' done = some (.ok y)) : x = y := by
  induction es generalizing es' done with
  | nil =>
    simp [takeAll, Trellis.map, pure_ok] at taking
    subst taking
    rw [values, pure_ok] at hx hy
    rw [← hx, ← hy]
  | cons e es more =>
    obtain ⟨b, bs, hb, hbs, rfl⟩ := takeAll_cons _ _ _ _ _ taking
    rw [values, bind_ok] at hx hy
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨c, hc, hy⟩ := hy
    have := ih e (.head _) whole parts b a c rel (fine e (.head _)) hb ha hc
    subst this
    cases a with
    | none => rw [pure_ok] at hx hy; rw [← hx, ← hy]
    | some v =>
      exact more bs (fun e h => ih e (.tail _ h)) (fun e h => fine e (.tail _ h)) hbs _ hx hy

theorem applied_take (m : Meaning) (name : Text) (layout : List Text) (items : List Value)
    (op : «claims».«Op») (es es' : List TE) (ih : ∀ e ∈ es, Takes m name layout items e)
    (fine : ∀ e ∈ es, Fine name e) (taking : takeAll name layout es = some (.ok es'))
    (whole parts : List Named) (rel : Apart name layout items whole parts) (x y : Option Value)
    (hx : «claims».«applied» m op es whole = some (.ok x))
    (hy : «claims».«applied» m op es' parts = some (.ok y)) : x = y := by
  obtain ⟨a, ha, hx⟩ := applied_ok _ _ _ _ _ hx
  obtain ⟨b, hb, hy⟩ := applied_ok _ _ _ _ _ hy
  have := values_take m name layout items es es' ih fine taking whole parts rel [] a b ha hb
  subst this
  rw [hx] at hy
  cases hy; rfl

theorem readsField_ok (name : Text) (layout : List Text) (f g : Field)
    (h : «copy».«readsField» f name layout = some (.ok g)) :
    fn g = fn f ∧ «copy».«reads» (fe f) name layout = some (.ok (fe g)) := by
  cases f
  rw [«copy».«readsField».eq_def] at h
  simp [bind_ok, pure_ok, map_ok] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨rfl, hb⟩

theorem fields_taken (name : Text) (layout : List Text) (vals vals' : List Field)
    (h : Trellis.map (m := M) vals (fun one => do pure (← «copy».«readsField» one name layout)) =
      some (.ok vals')) :
    vals'.map fn = vals.map fn ∧ takeAll name layout (vals.map fe) = some (.ok (vals'.map fe)) := by
  unfold takeAll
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
    obtain ⟨label, value⟩ := readsField_ok _ _ _ _ hg
    refine ⟨by simp [label, names], ?_⟩
    simp [List.mapM_cons, bind_ok, pure_ok, map_ok, value, all]

/-- The bindings after the record, read through its fields. -/
theorem letIn_take (m : Meaning) (name : Text) (layout : List Text) (items : List Value)
    (bs bs' : List Field) (result result' : TE)
    (ih : ∀ f ∈ bs, Takes m name layout items (fe f)) (ihr : Takes m name layout items result)
    (fine : ∀ f ∈ bs, Fine name (fe f) ∧ fn f ≠ name ∧ ∀ rest, name ++ text "." ++ rest ≠ fn f)
    (finer : Fine name result)
    (taking : Trellis.map (m := M) bs (fun one => do pure (← «copy».«readsField» one name layout)) =
      some (.ok bs'))
    (tr : «copy».«reads» result name layout = some (.ok result'))
    (whole parts : List Named) (rel : Apart name layout items whole parts) (x y : Option Value)
    (hx : letIn m bs result whole = some (.ok x)) (hy : letIn m bs' result' parts = some (.ok y)) : x = y := by
  induction bs generalizing bs' whole parts with
  | nil =>
    simp [Trellis.map, pure_ok] at taking
    subst taking
    exact ihr whole parts result' x y rel finer tr hx hy
  | cons f rest more =>
    unfold Trellis.map at taking more
    rw [List.mapM_cons] at taking
    simp [bind_ok, pure_ok, map_ok] at taking
    obtain ⟨g, hg, gs, hgs, rfl⟩ := taking
    obtain ⟨label, value⟩ := readsField_ok _ _ _ _ hg
    rw [letIn_cons, bind_ok] at hx hy
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    obtain ⟨fineF, other, field⟩ := fine f (.head _)
    have := ih f (.head _) whole parts (fe g) a b rel fineF value ha hb
    subst this
    cases a with
    | none => rw [pure_ok] at hx hy; rw [← hx, ← hy]
    | some v =>
      dsimp only at hx hy
      rw [label] at hy
      exact more gs (fun f h => ih f (.tail _ h)) (fun f h => fine f (.tail _ h))
        (by simpa using hgs) (whole ++ [⟨fn f, v⟩]) (parts ++ [⟨fn f, v⟩])
        (apart_snoc _ _ _ _ _ rel _ other field) hx hy

theorem takes (m : Meaning) (name : Text) (layout : List Text) (items : List Value) (e : TE) :
    Takes m name layout items e := by
  induction n : sizeOf e using Nat.strongRecOn generalizing e with
  | _ size ih =>
    subst n
    have smaller : ∀ e' : TE, sizeOf e' < sizeOf e → Takes m name layout items e' := fun e' h => ih _ h e' rfl
    clear ih
    intro whole parts e' x y rel fine hn hx hy
    obtain ⟨line, kind, coercion, node⟩ := e
    obtain ⟨⟨R, hR, noR⟩, ⟨I, hI, noI, notI⟩, ⟨U, hU, notU⟩, honly⟩ := fine
    rw [«copy».«reads».eq_def] at hn
    dsimp only at hn
    simp only [bind_ok, pure_ok] at hn
    obtain ⟨node', hn, rfl⟩ := hn
    cases node
    all_goals
      rw [«claims».«reads».eq_def] at hR
      rw [«claims».«inside».eq_def] at hI
      rw [«claims».«underCalls».eq_def] at hU
      rw [«copy».«onlyRead».eq_def] at honly
      rw [«claims».«valueOf».eq_def] at hx
      rw [«copy».«readsNode».eq_def] at hn
      dsimp only at hR hI hU honly hx hn
    case TLocal v =>
      cases (pure_ok _ _).mp hn
      have other : v ≠ name := by
        rw [pure_ok] at honly
        simpa using honly
      cases (pure_ok _ _).mp hR
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      have hx := local_ok whole v x (by simpa using hx)
      have hy := local_ok parts v y (by simpa using hy)
      rw [hx, hy, rel.2.2.2 v other (fun r c => noR r (by simp [c]))]
    case TField record offset =>
      rw [«claims».«under».eq_def] at hI hU; dsimp only at hI hU; rw [pure_bind] at hI hU
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      obtain ⟨l, k, c, inner⟩ := record
      by_cases isName : inner = .«TLocal» name
      · subst isName
        dsimp only at hn
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨field, hf, rfl⟩ := hn
        dsimp only at hy
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        rw [bind_ok] at hx
        obtain ⟨u, hu, hx⟩ := hx
        have hu := local_ok whole name u (by simpa using hu)
        rw [rel.1] at hu
        subst hu
        dsimp only at hx
        rw [bind_ok] at hx
        obtain ⟨v, hv, hx⟩ := hx
        rw [pure_ok] at hx
        have hy := local_ok parts (name ++ text "." ++ field) y (by simpa using hy)
        rw [hy, ← hx, rel.2.1 offset.toNat field v (index_ok _ _ _ hf).2 (index_ok _ _ _ hv).2]
      · by_cases isLocal : ∃ v, inner = .«TLocal» v
        · obtain ⟨v, rfl⟩ := isLocal
          have other : v ≠ name := fun e => isName (by rw [e])
          dsimp only at hn
          have same : (v == name) = false := by simpa using other
          simp [same, pure_ok, bind_ok] at hn
          subst hn
          rw [«claims».«reads».eq_def] at hR; dsimp only at hR
          cases (pure_ok _ _).mp hR
          refine agree_apart m name layout items
            (.«TExpr» line kind coercion (.«TField» (.«TExpr» l k c (.«TLocal» v)) offset)) whole parts [v] x y rel
            ?_ noR (by simpa using fun e => other e.symm) ?_ ?_
          · rw [«claims».«reads».eq_def]; dsimp only; rw [«claims».«reads».eq_def]; rfl
          · rw [«claims».«valueOf».eq_def]; exact hx
          · rw [«claims».«valueOf».eq_def]; exact hy
        · have hn' : («copy».«reads» (.«TExpr» l k c inner) name layout >>= fun r =>
              pure (.«TField» r offset)) = some (.ok node') := by
            cases inner <;> first | exact hn | exact absurd ⟨_, rfl⟩ isLocal
          have notLocal : «copy».«isLocal» (.«TExpr» l k c inner) = some (.ok false) := by
            rw [«copy».«isLocal».eq_def]
            cases inner <;> first | rfl | exact absurd ⟨_, rfl⟩ isLocal
          rw [bind_ok] at hn'
          obtain ⟨b, hb, hn'⟩ := hn'
          cases (pure_ok _ _).mp hn'
          dsimp only at hy
          have only : «copy».«onlyRead» (.«TExpr» l k c inner) name = some (.ok true) := by
            rw [notLocal, ok_bind] at honly
            simpa [bind_pure] using honly
          have kids := fine_parts name [.«TExpr» l k c inner] R I U (by simpa using ⟨R, hR, fun _ h => h⟩) noR
            hI noI notI hU notU (by simpa using only)
          rw [bind_ok] at hx hy
          obtain ⟨u, hu, hx⟩ := hx
          obtain ⟨v, hv, hy⟩ := hy
          have := smaller (.«TExpr» l k c inner) (by simp; omega) whole parts b u v rel (kids _ (by simp))
            hb hu hv
          subst this
          rw [hx] at hy; cases hy; rfl
    case TIndex items' at' =>
      rw [«claims».«under».eq_def] at hI hU; dsimp only at hI hU; rw [pure_bind] at hI hU
      simp [bind_ok, pure_ok, map_ok] at hn hR
      obtain ⟨b, hb, d, hd, rfl⟩ := hn
      obtain ⟨Ri, hi, Ra, ha, rfl⟩ := hR
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      have only := and_ok _ _ (by simpa [bind_pure] using honly)
      have kids := fine_parts name [items', at'] (Ri ++ Ra) I U
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨⟨Ri, hi, fun _ h => List.mem_append_left _ h⟩, ⟨Ra, ha, fun _ h => List.mem_append_right _ h⟩⟩)
        noR hI noI notI hU notU (by simpa using only)
      refine applied_take m name layout items _ [items', at'] [b, d] (fun e h => smaller e ?_) kids
        (takeAll_two _ _ _ _ _ _ hb hd) whole parts rel x y hx hy
      simp at h; rcases h with rfl | rfl <;> simp <;> omega
    case TNot operand =>
      rw [«claims».«under».eq_def] at hI hU; dsimp only at hI hU; rw [pure_bind] at hI hU
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨b, hb, rfl⟩ := hn
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      have kids := fine_parts name [operand] R I U (by simpa using ⟨R, hR, fun _ h => h⟩) noR hI noI notI hU notU (by simpa using honly)
      refine applied_take m name layout items _ [operand] [b] (fun e h => smaller e ?_) kids
        (takeAll_one _ _ _ _ hb) whole parts rel x y hx hy
      simp at h; subst h; simp; omega
    case TNegate operand =>
      rw [«claims».«under».eq_def] at hI hU; dsimp only at hI hU; rw [pure_bind] at hI hU
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨b, hb, rfl⟩ := hn
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      have kids := fine_parts name [operand] R I U (by simpa using ⟨R, hR, fun _ h => h⟩) noR hI noI notI hU notU (by simpa using honly)
      refine applied_take m name layout items _ [operand] [b] (fun e h => smaller e ?_) kids
        (takeAll_one _ _ _ _ hb) whole parts rel x y hx hy
      simp at h; subst h; simp; omega
    case TLiteral operand =>
      rw [«claims».«under».eq_def] at hI hU; dsimp only at hI hU; rw [pure_bind] at hI hU
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨b, hb, rfl⟩ := hn
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      have kids := fine_parts name [operand] R I U (by simpa using ⟨R, hR, fun _ h => h⟩) noR hI noI notI hU notU (by simpa using honly)
      refine applied_take m name layout items _ [operand] [b] (fun e h => smaller e ?_) kids
        (takeAll_one _ _ _ _ hb) whole parts rel x y hx hy
      simp at h; subst h; simp; omega
    case TConstruct constructor args =>
      rw [«claims».«under».eq_def] at hI hU; dsimp only at hI hU; rw [pure_bind] at hI hU
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨args', hargs, rfl⟩ := hn
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      have kids := fine_parts name args R I U (fun e h => allReads_ok args 0 (by omega) R hR e (by simpa using h))
        noR hI noI notI hU notU (all_ok _ _ honly)
      refine applied_take m name layout items _ args args' (fun e h => smaller e ?_) kids
        (by simpa [takeAll, bind_pure] using hargs) whole parts rel x y hx hy
      have := List.sizeOf_lt_of_mem h; simp; omega
    case TInt =>
      cases (pure_ok _ _).mp hn
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      rw [hx] at hy; cases hy; rfl
    case TNum =>
      cases (pure_ok _ _).mp hn
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      rw [hx] at hy; cases hy; rfl
    case TStr =>
      cases (pure_ok _ _).mp hn
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      rw [hx] at hy; cases hy; rfl
    case TBool =>
      cases (pure_ok _ _).mp hn
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      rw [hx] at hy; cases hy; rfl
    case TNullary =>
      cases (pure_ok _ _).mp hn
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      rw [hx] at hy; cases hy; rfl
    case TChoose condition yes no =>
      rw [«claims».«under».eq_def] at hI hU; dsimp only at hI hU; rw [pure_bind] at hI hU
      simp [bind_ok, pure_ok, map_ok] at hn hR
      obtain ⟨c', hc', y', hy', n', hn', rfl⟩ := hn
      obtain ⟨Rc, hc, Ry, hry, Rn, hrn, rfl⟩ := hR
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      have only : «copy».«onlyRead» condition name = some (.ok true) ∧
          «copy».«onlyRead» yes name = some (.ok true) ∧ «copy».«onlyRead» no name = some (.ok true) := by
        rw [bind_ok] at honly
        obtain ⟨a, ha, h⟩ := honly
        cases a
        · simp [bind_ok, pure_ok] at h
        · simp only [ite_true] at h
          rw [bind_ok] at h
          obtain ⟨b, hb, h⟩ := h
          rw [pure_bind] at h
          cases b
          · simp [bind_ok, pure_ok] at h
          · exact ⟨ha, hb, by simpa [bind_pure] using h⟩
      have kids := fine_parts name [condition, yes, no] (Rc ++ Ry ++ Rn) I U
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨⟨Rc, hc, fun _ h => List.mem_append_left _ (List.mem_append_left _ h)⟩,
              ⟨Ry, hry, fun _ h => List.mem_append_left _ (List.mem_append_right _ h)⟩,
              ⟨Rn, hrn, fun _ h => List.mem_append_right _ h⟩⟩)
        (by simpa [List.append_assoc] using noR) (by simpa using hI) noI notI (by simpa using hU) notU
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact only)
      rw [bind_ok] at hx hy
      obtain ⟨v, hv, hx⟩ := hx
      obtain ⟨w, hw, hy⟩ := hy
      have := smaller condition (by simp; omega) whole parts c' v w rel (kids _ (by simp)) hc' hv hw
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
          · exact smaller no (by simp; omega) whole parts n' x y rel (kids _ (by simp)) hn' hx hy
          · exact smaller yes (by simp; omega) whole parts y' x y rel (kids _ (by simp)) hy' hx hy
    case TBinary operator left right about =>
      rw [«claims».«under».eq_def] at hI hU; dsimp only at hI hU; rw [pure_bind] at hI hU
      simp [bind_ok, pure_ok, map_ok] at hn hR
      obtain ⟨b, hb, d, hd, rfl⟩ := hn
      obtain ⟨Rl, hl, Rr, hr, rfl⟩ := hR
      have only := and_ok _ _ (by simpa [bind_pure] using honly)
      have kids := fine_parts name [left, right] (Rl ++ Rr) I U
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨⟨Rl, hl, fun _ h => List.mem_append_left _ h⟩, ⟨Rr, hr, fun _ h => List.mem_append_right _ h⟩⟩)
        noR (by simpa using hI) noI notI (by simpa using hU) notU
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact only)
      have al : Takes m name layout items left := smaller left (by simp; omega)
      have ar : Takes m name layout items right := smaller right (by simp; omega)
      have ux := binary_is m line kind coercion operator left right about whole
      have uy := binary_is m line kind coercion operator b d about parts
      rw [«claims».«valueOf».eq_def] at ux
      dsimp only at ux
      rw [ux] at hx
      rw [uy] at hy
      split at hx
      · rename_i short
        rw [ite_eq_left short, bind_ok] at hy
        rw [bind_ok] at hx
        obtain ⟨v, hv, hx⟩ := hx
        obtain ⟨w, hw, hy⟩ := hy
        have := al whole parts b v w rel (kids _ (by simp)) hb hv hw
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
              exact ar whole parts d x y rel (kids _ (by simp)) hd hx hy
      · rename_i long
        rw [ite_eq_right long] at hy
        refine applied_take m name layout items _ [left, right] [b, d] (fun e h => ?_) kids
          (takeAll_two _ _ _ _ _ _ hb hd) whole parts rel x y hx hy
        simp at h; rcases h with rfl | rfl <;> assumption
    case TDirect id types args passed effects =>
      -- a call is left as it is, and reads nothing of `name`
      cases (pure_ok _ _).mp hn
      have same : U = R := by
        rw [hR] at hU
        cases hU; rfl
      refine agree_apart m name layout items
        (.«TExpr» line kind coercion (.«TDirect» id types args passed effects)) whole parts R x y rel
        ?_ noR (same ▸ notU) ?_ hy
      · rw [«claims».«reads».eq_def]; exact hR
      · rw [«claims».«valueOf».eq_def]; exact hx
    case TLetIn bindings result =>
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨bindings', hbs, result', hr, rfl⟩ := hn
      simp only [map_fieldExpr, pure_bind] at hR hU
      simp only [map_fieldExpr, map_fieldName, pure_bind] at hI
      simp [bind_ok, pure_ok, map_ok] at hR hI hU honly
      obtain ⟨Rb, hRb, Rr, hRr, rfl⟩ := hR
      obtain ⟨Ib, hIb, Ir, hIr, rfl⟩ := hI
      obtain ⟨Ub, hUb, Ur, hUr, rfl⟩ := hU
      have only := honly
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      have hx := within_ok m bindings result 0 whole x (by omega) hx
      have hy := within_ok m bindings' result' 0 parts y (by omega) hy
      simp only [Int.toNat_zero, List.drop_zero] at hx hy
      simp only [List.mem_append, not_or] at notI notU
      obtain ⟨notB, notIb, notIr⟩ := notI
      obtain ⟨noIn, noIbr⟩ := noField_append _ _ _ noI
      obtain ⟨noIb, noIr⟩ := noField_append _ _ _ noIbr
      have fine : ∀ f ∈ bindings, Fine name (fe f) ∧ fn f ≠ name ∧ ∀ rest, name ++ text "." ++ rest ≠ fn f := by
        intro f hf
        have he : fe f ∈ bindings.map fe := List.mem_map_of_mem hf
        obtain ⟨Re, hRe, sR⟩ := allReads_ok _ 0 (by omega) Rb hRb (fe f) (by simpa using he)
        obtain ⟨Ie, hIe, sI⟩ := allInside_ok _ 0 (by omega) Ib hIb (fe f) (by simpa using he)
        obtain ⟨Ue, hUe, sU⟩ := allUnderCalls_ok _ 0 (by omega) Ub hUb (fe f) (by simpa using he)
        have named : fn f ∈ bindings.map fn := List.mem_map_of_mem hf
        refine ⟨⟨⟨Re, hRe, noField_within _ _ _ (noField_append _ _ _ noR).1 sR⟩,
          ⟨Ie, hIe, noField_within _ _ _ noIb sI, fun h => notIb (sI _ h)⟩,
          ⟨Ue, hUe, fun h => notU.1 (sU _ h)⟩, ?_⟩,
          fun h => notB (h ▸ named), fun rest h => noIn rest (h ▸ named)⟩
        have := all_ok _ _ only.2 f hf
        rwa [fieldExpr_is, pure_bind] at this
      have finer : Fine name result :=
        ⟨⟨Rr, hRr, (noField_append _ _ _ noR).2⟩, ⟨Ir, hIr, noIr, notIr⟩, ⟨Ur, hUr, notU.2⟩, only.1⟩
      refine letIn_take m name layout items bindings bindings' result result' (fun f h => ?_) ?_ fine finer
        (by simpa [bind_pure] using hbs) hr whole parts rel x y hx hy
      · have := field_smaller f bindings h
        exact smaller _ (by simp; omega)
      · exact smaller _ (by simp; omega)
    case TRecordValue spread vals layout' =>
      rw [«claims».«under».eq_def] at hI hU; dsimp only at hI hU
      simp only [map_fieldExpr, map_fieldName, pure_bind] at hx hR hI hU honly
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨spread', hs, vals', hv, rfl⟩ := hn
      obtain ⟨names, all⟩ := fields_taken name layout vals vals' (by simpa [bind_pure] using hv)
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      simp only [map_fieldExpr, map_fieldName, pure_bind, names] at hy
      have fields : ∀ e ∈ vals.map fe, Takes m name layout items e := by
        intro e h
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
        have := field_smaller f vals hf
        exact smaller _ (by simp; omega)
      cases spread with
      | none =>
        cases (pure_ok _ _).mp hs
        dsimp only at hx hy hR hI hU
        rw [pure_bind] at hI hU
        dsimp only at honly
        simp only [pure_bind, ite_true, bind_pure] at honly
        have only : ∀ e ∈ vals.map fe, «copy».«onlyRead» e name = some (.ok true) := by
          intro e he
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
          have := all_ok _ _ honly f hf
          rwa [fieldExpr_is, pure_bind] at this
        have kids := fine_parts name (vals.map fe) R I U
          (fun e h => allReads_ok _ 0 (by omega) R hR e (by simpa using h)) noR hI noI notI hU notU only
        rw [bind_ok] at hx hy
        obtain ⟨u, hu, hx⟩ := hx
        obtain ⟨v, hv, hy⟩ := hy
        have := values_take m name layout items _ _ fields kids all whole parts rel [] u v
          (by simpa using valuesOf_ok m _ whole 0 [] u (by omega) hu)
          (by simpa using valuesOf_ok m _ parts 0 [] v (by omega) hv)
        subst this
        rw [hx] at hy; cases hy; rfl
      | some base =>
        rw [map_ok] at hs
        obtain ⟨base', hb, rfl⟩ := hs
        dsimp only at hx hy hR hI hU honly
        simp only [pure_bind] at hR hI hU
        rw [bind_ok] at hR
        obtain ⟨Rb, hRb, hR⟩ := hR
        rw [bind_ok] at hR
        obtain ⟨Rv, hRv, hR⟩ := hR
        cases (pure_ok _ _).mp hR
        have o := and_ok _ _ (by simpa only [bind_pure] using honly)
        have only : ∀ e ∈ base :: vals.map fe, «copy».«onlyRead» e name = some (.ok true) := by
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact o.1
          · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
            have := all_ok _ _ o.2 f hf
            rwa [fieldExpr_is, pure_bind] at this
        have kids := fine_parts name (base :: vals.map fe) (Rb ++ Rv) I U
          (fun e h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact ⟨Rb, hRb, fun _ h => List.mem_append_left _ h⟩
            · obtain ⟨Re, hRe, sub⟩ := allReads_ok _ 0 (by omega) Rv hRv e (by simpa using h)
              exact ⟨Re, hRe, fun n h => List.mem_append_right _ (sub n h)⟩)
          noR (by simpa using hI) noI notI (by simpa using hU) notU only
        refine applied_take m name layout items _ (base :: vals.map fe) (base' :: vals'.map fe)
          (fun e h => ?_) kids ?_ whole parts rel x y (by simpa using hx) (by simpa using hy)
        · rcases List.mem_cons.mp h with rfl | h
          · exact smaller _ (by simp; omega)
          · exact fields e h
        · unfold takeAll Trellis.map at all ⊢
          simp [List.mapM_cons, bind_ok, pure_ok, map_ok, hb, all]
    all_goals
      cases (pure_ok _ _).mp hn
      rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
      exact ((pure_ok none x).mp hx).symm.trans ((pure_ok none y).mp hy)

theorem keptBefore_ok (bs : List Field) (stop at' : Int) (low : 0 ≤ at') (within : stop ≤ bs.length)
    (done r : List Field) (h : «copy».«keptBefore» bs stop at' done = some (.ok r)) :
    r = done ++ (bs.take stop.toNat).drop at'.toNat := by
  induction n : (stop - at').toNat generalizing at' done with
  | zero =>
    rw [«copy».«keptBefore».eq_def] at h
    have high : at' ≥ stop := by omega
    simp [high, pure_ok] at h
    rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
    simp [← h]
  | succ k ih =>
    rw [«copy».«keptBefore».eq_def] at h
    have high : ¬ at' ≥ stop := by omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨next, hn, f, hf, h⟩ := h
    have := add_ok _ _ _ hn
    subst this
    have got := (index_ok _ _ _ hf).2
    have : (bs.take stop.toNat)[at'.toNat]? = some f := by
      rw [List.getElem?_take_of_lt (by omega)]; exact got
    rw [drop_of_get _ _ _ this, ih (at' + 1) (by omega) _ h (by omega),
      show (at' + 1).toNat = at'.toNat + 1 by omega]
    simp

theorem readsAfter_ok (name : Text) (layout : List Text) (bs : List Field) (at' : Int) (low : 0 ≤ at')
    (done r : List Field) (h : «copy».«readsAfter» bs at' name layout done = some (.ok r)) :
    ∃ tail, r = done ++ tail ∧
      Trellis.map (m := M) (bs.drop at'.toNat) (fun one => do pure (← «copy».«readsField» one name layout)) =
        some (.ok tail) := by
  induction n : bs.length - at'.toNat generalizing at' done with
  | zero =>
    rw [«copy».«readsAfter».eq_def] at h
    have high : at' ≥ Trellis.length bs := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, pure_ok] at h
    refine ⟨[], by simp [h], ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ k ih =>
    rw [«copy».«readsAfter».eq_def] at h
    have high : ¬ at' ≥ Trellis.length bs := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨f, hf, g, hg, next, hn, h⟩ := h
    have := add_ok _ _ _ hn
    subst this
    obtain ⟨tail, rfl, rest⟩ := ih (at' + 1) (by omega) _ h (by omega)
    rw [show (at' + 1).toNat = at'.toNat + 1 by omega] at rest
    refine ⟨g :: tail, by simp, ?_⟩
    have field : «copy».«readsField» f name layout = some (.ok g) := by
      rw [«copy».«readsField».eq_def]
      cases f
      exact hg
    rw [drop_of_get _ _ _ (index_ok _ _ _ hf).2]
    unfold Trellis.map at rest ⊢
    rw [List.mapM_cons]
    simp [bind_ok, pure_ok, map_ok, field]
    simpa [bind_pure] using rest

theorem bindingsAfter_ok (bs : List Field) (at' : Int) (low : 0 ≤ at') (done r : List Field)
    (h : «claims».«bindingsAfter» bs at' done = some (.ok r)) : r = done ++ bs.drop at'.toNat := by
  induction n : bs.length - at'.toNat generalizing at' done with
  | zero =>
    rw [«claims».«bindingsAfter».eq_def] at h
    have high : at' ≥ Trellis.length bs := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, pure_ok] at h
    rw [List.drop_eq_nil_of_le (by omega)]; simp [← h]
  | succ k ih =>
    rw [«claims».«bindingsAfter».eq_def] at h
    have high : ¬ at' ≥ Trellis.length bs := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨next, hn, f, hf, h⟩ := h
    have := add_ok _ _ _ hn
    subst this
    rw [drop_of_get _ _ _ (index_ok _ _ _ hf).2, ih (at' + 1) (by omega) _ h (by omega),
      show (at' + 1).toNat = at'.toNat + 1 by omega]
    simp

theorem noneTwice_ok (items : List Text) (at' : Int) (low : 0 ≤ at')
    (h : «claims».«noneTwice» items at' = some (.ok true)) : (items.drop at'.toNat).Nodup := by
  induction n : items.length - at'.toNat generalizing at' with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; exact List.nodup_nil
  | succ k ih =>
    rw [«claims».«noneTwice».eq_def] at h
    have high : ¬ at' ≥ Trellis.length items := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨x, hx, next, hn, hl, next', hn', h⟩ := h
    have := add_ok _ _ _ hn
    subst this
    have := add_ok _ _ _ hn'
    subst this
    rw [drop_of_get _ _ _ (index_ok _ _ _ hx).2, List.nodup_cons]
    have absent := has_ok _ _ (at' + 1) (by omega) false hl
    rw [show (at' + 1).toNat = at'.toNat + 1 by omega] at absent
    refine ⟨by simpa using absent, ?_⟩
    have := ih (at' + 1) (by omega) h (by omega)
    rwa [show (at' + 1).toNat = at'.toNat + 1 by omega] at this

theorem place_ok (items : List Text) (wanted : Text) (at' p : Int) (low : 0 ≤ at')
    (inside : wanted ∈ items.drop at'.toNat) (h : «claims».«place» items wanted at' = some (.ok p)) :
    0 ≤ p ∧ items[p.toNat]? = some wanted := by
  induction n : items.length - at'.toNat generalizing at' with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)] at inside
    cases inside
  | succ k ih =>
    rw [«claims».«place».eq_def] at h
    have high : ¬ at' ≥ Trellis.length items := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨x, hx, h⟩ := h
    have got := (index_ok _ _ _ hx).2
    split at h
    · rename_i same
      rw [pure_ok] at h
      subst h
      have : x = wanted := by simpa using same
      exact ⟨low, this ▸ got⟩
    · rename_i differs
      simp [bind_ok, pure_ok, map_ok] at h
      obtain ⟨next, hn, h⟩ := h
      have := add_ok _ _ _ hn
      subst this
      rw [drop_of_get _ _ _ got, List.mem_cons] at inside
      rcases inside with e | inside
      · exact absurd (by simp [e]) differs
      · rw [show at'.toNat + 1 = (at' + 1).toNat by omega] at inside
        exact ih (at' + 1) (by omega) inside h (by omega)

theorem map_get {α β : Type} (f : α → M β) (list : List α) (r : List β)
    (h : Trellis.map (m := M) list f = some (.ok r)) :
    r.length = list.length ∧ ∀ (i : Nat) (a : α) (b : β), list[i]? = some a → r[i]? = some b →
      f a = some (.ok b) := by
  unfold Trellis.map at h
  induction list generalizing r with
  | nil =>
    simp [pure_ok] at h
    subst h
    exact ⟨rfl, by simp⟩
  | cons x rest ih =>
    rw [List.mapM_cons] at h
    simp [bind_ok, pure_ok, map_ok] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨len, got⟩ := ih ys hys
    refine ⟨by simp [len], fun i a b ha hb => ?_⟩
    cases i with
    | zero => simp at ha hb; subst ha hb; exact hy
    | succ i => exact got i a b (by simpa using ha) (by simpa using hb)

/-- The names of a record's fields, naming their values. -/
def fields (name : Text) (vals : List Field) (vs : List Value) : List Named :=
  List.zipWith (fun f v => ⟨name ++ text "." ++ fn f, v⟩) vals vs

def pre (name : Text) (f : Field) : Field := .«TFieldValue» (name ++ text "." ++ fn f) (fe f)

theorem prefixed_is (name : Text) (f : Field) : «copy».«prefixed» f name = pure (pre name f) := by
  cases f
  rw [«copy».«prefixed».eq_def]
  rfl

theorem look_fields (name : Text) (env : List Named) (vals : List Field) (vs : List Value)
    (nodup : (vals.map fn).Nodup) (i : Nat) (f : Field) (v : Value)
    (hf : vals[i]? = some f) (hv : vs[i]? = some v) :
    look (env ++ fields name vals vs) (name ++ text "." ++ fn f) = some v := by
  induction vals generalizing env vs i with
  | nil => simp at hf
  | cons g rest ih =>
    cases vs with
    | nil => simp at hv
    | cons w ws =>
      rw [List.map_cons, List.nodup_cons] at nodup
      have split : env ++ fields name (g :: rest) (w :: ws) =
          (env ++ [⟨name ++ text "." ++ fn g, w⟩]) ++ fields name rest ws := by
        simp [fields]
      rw [split]
      cases i with
      | zero =>
        simp at hf hv
        subst hf hv
        rw [look_other, look_snoc]
        · simp
        · intro b hb same
          unfold fields at hb
          rw [List.zipWith_eq_zipWith_take_min] at hb
          obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hb
          rw [List.getElem_zipWith] at eq
          subst eq
          have : fn (rest[j]'(by simp at hj; omega)) = fn g := by
            have := List.append_cancel_left same
            simpa using this
          exact nodup.1 (this ▸ List.mem_map_of_mem (List.getElem_mem _))
      | succ i => exact ih _ ws nodup.2 i (by simpa using hf) (by simpa using hv)

/-- The fields, bound one after another, get what they got in the record. -/
theorem fields_bound (m : Meaning) (name : Text) (env : List Named) (vals : List Field)
    (clean : ∀ f ∈ vals, ∃ R, «claims».«reads» (fe f) = some (.ok R) ∧ NoField name R) :
    ∀ (more : List Named) (done all : List Value) (mid : Option (List Named)),
      (∀ b ∈ more, ∃ rest, b.«name» = name ++ text "." ++ rest) →
      values m env (vals.map fe) done = some (.ok (some all)) →
      after m (vals.map (pre name)) (env ++ more) = some (.ok mid) →
      ∃ vs, all = done ++ vs ∧ vs.length = vals.length ∧ mid = some (env ++ more ++ fields name vals vs) := by
  induction vals with
  | nil =>
    intro more done all mid _ hv ha
    rw [List.map_nil, values, pure_ok] at hv
    rw [List.map_nil, after, pure_ok] at ha
    cases hv
    exact ⟨[], by simp, rfl, by simp [fields, ← ha]⟩
  | cons f rest ih =>
    intro more done all mid named hv ha
    rw [List.map_cons, values, bind_ok] at hv
    obtain ⟨a, hva, hv⟩ := hv
    rw [List.map_cons, after, bind_ok] at ha
    obtain ⟨b, hvb, ha⟩ := ha
    obtain ⟨R, hR, no⟩ := clean f (.head _)
    have : b = a := by
      refine agrees m (fe f) (env ++ more) env R b a hR (fun n hn => look_other _ _ _ (fun x hx same => ?_)) hvb hva
      obtain ⟨r, e⟩ := named x hx
      exact no r ((e.symm.trans same) ▸ hn)
    subst this
    cases b with
    | none => rw [pure_ok] at hv; cases hv
    | some v =>
      dsimp only [pre, fn] at ha hv
      rw [List.append_assoc] at ha
      obtain ⟨vs, eq, len, hm⟩ := ih (fun f h => clean f (.tail _ h))
        (more ++ [⟨name ++ text "." ++ fn f, v⟩]) (done ++ [v]) all mid
        (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact named x hx
          · simp at hx; subst hx; exact ⟨fn f, by simp⟩)
        hv (by cases f; exact ha)
      refine ⟨v :: vs, by simp [eq], by simp [len], ?_⟩
      rw [hm]
      simp [fields]

theorem names_ok (name : Text) (e : TE) (L : List Text) (h : «claims».«names» e = some (.ok L))
    (no : NoField name L) :
    (∃ R, «claims».«reads» e = some (.ok R) ∧ NoField name R) ∧
      ∃ I, «claims».«inside» e = some (.ok I) ∧ NoField name I := by
  rw [«claims».«names».eq_def] at h
  simp [bind_ok, pure_ok, map_ok] at h
  obtain ⟨R, hR, I, hI, rfl⟩ := h
  exact ⟨⟨R, hR, (noField_append _ _ _ no).1⟩, ⟨I, hI, (noField_append _ _ _ no).2⟩⟩

theorem lacks (list : List Text) (name : Text)
    (h : (not <$> «claims».«has» list name 0) = some (.ok true)) : name ∉ list := by
  rw [map_ok] at h
  obtain ⟨b, hb, no⟩ := h
  cases b with
  | true => cases no
  | false => simpa using has_ok _ _ 0 (by omega) false hb

theorem takes_step (meaning : Meaning) (bindings : List Field) (result : TE) (at' : Int)
    (outer : List Named) (low : 0 ≤ at') (beyond : ¬ at' ≥ Trellis.length bindings)
    (hyes : «claims».«isRecordToTake» bindings result at' = some (.ok true)) (value : Value)
    (ho : «claims».«within» meaning bindings 0 result outer = some (.ok (some value)))
    (next : «record at bindings result» Int (List Field) TE)
    (hstep : «copy».«step» bindings result at' = some (.ok next)) (worked : Option Value)
    (hw : «claims».«within» meaning next.«bindings» 0 next.«result» outer = some (.ok worked)) :
    worked = some value := by
  have hrecord := hyes
  have original := within_ok meaning bindings result 0 outer _ (by omega) ho
  have changed := within_ok meaning next.«bindings» next.«result» 0 outer _ (by omega) hw
  simp only [Int.toNat_zero, List.drop_zero] at original changed
  -- the step, when it leaves the bindings alone
  have kept : next.«bindings» = bindings → next.«result» = result → worked = some value := by
    intro a b
    rw [a, b, original] at changed
    cases changed; rfl
  rw [«copy».«step».eq_def] at hstep
  dsimp only at hstep
  rw [bind_ok] at hstep
  obtain ⟨plus, _, hstep⟩ := hstep
  rw [pure_bind, bind_ok] at hstep
  obtain ⟨binding, hb, hstep⟩ := hstep
  have got := (index_ok _ _ _ hb).2
  rw [«claims».«isRecordToTake».eq_def, hb, ok_bind] at hrecord
  obtain ⟨name, ⟨line, kind, coercion, node⟩⟩ := binding
  dsimp only at hrecord hstep
  cases node
  all_goals dsimp only at hrecord hstep
  case TRecordValue spread vals layout =>
    cases coercion with
    | some c =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | none =>
    cases spread with
    | some base =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | none =>
    dsimp only at hrecord hstep
    simp only [map_fieldName, pure_bind, bind_pure] at hrecord
    obtain ⟨c1, r⟩ := and_ok _ _ hrecord
    simp only [Bool.false_eq_true, ite_false] at r
    obtain ⟨c2, r⟩ := and_ok _ _ r
    rw [bind_ok] at r
    obtain ⟨next1, hn1, r⟩ := r
    have := add_ok _ _ _ hn1
    subst this
    rw [bind_ok] at r
    obtain ⟨post, hpost, r⟩ := r
    have hpost := bindingsAfter_ok bindings (at' + 1) (by omega) [] post hpost
    simp only [List.nil_append] at hpost
    rw [bind_ok] at r
    obtain ⟨later, hlater, r⟩ := r
    cases later with
    | true => simp [pure_ok] at r
    | false =>
    simp only [Bool.not_false, ite_true] at r
    rw [bind_ok] at r
    obtain ⟨L, hL, r⟩ := r
    obtain ⟨c4, r⟩ := and_ok _ _ r
    obtain ⟨c5, r⟩ := and_ok _ _ r
    rw [bind_ok] at r
    obtain ⟨next2, hn2, r⟩ := r
    have := add_ok _ _ _ hn2
    subst this
    rw [bind_ok] at r
    obtain ⟨post2, hpost2, r⟩ := r
    have hpost2 := bindingsAfter_ok bindings (at' + 1) (by omega) [] post2 hpost2
    simp only [List.nil_append] at hpost2
    rw [← hpost] at hpost2
    subst post2
    obtain ⟨c6, r⟩ := and_ok _ _ r
    rw [bind_ok] at r
    obtain ⟨U, hU, r⟩ := r
    rw [bind_ok] at r
    obtain ⟨called, hcalled, r⟩ := r
    cases called with
    | true => simp [pure_ok] at r
    | false =>
    simp only [Bool.not_false, ite_true] at r
    rw [bind_ok] at r
    obtain ⟨I, hI, r⟩ := r
    have c8 : name ∉ I := lacks I name (by rwa [← map_eq_pure_bind] at r)
    have notU : name ∉ U := by simpa using has_ok U name 0 (by omega) false hcalled
    have notLater : name ∉ post.map fn := by simpa using has_ok _ name 0 (by omega) false hlater
    have written : (vals.map fn).Nodup := by simpa using noneTwice_ok _ 0 (by omega) c1
    have covered : ∀ field ∈ layout, field ∈ vals.map fn := by
      intro field hf
      simpa using has_ok _ _ 0 (by omega) true (all_ok _ _ c2 field hf)
    -- the step: either nothing changes, or the record is taken apart
    rw [bind_ok] at hstep
    obtain ⟨first, hfirst, hstep⟩ := hstep
    cases first with
    | false =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | true =>
    simp only [ite_true] at hstep
    have onlyResult := hfirst
    rw [bind_ok] at hstep
    obtain ⟨second, onlyAll, hstep⟩ := hstep
    rw [pure_bind] at hstep
    cases second with
    | false =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | true =>
    simp only [ite_true, bind_pure] at hstep
    have onlyAll : Trellis.all (m := M) bindings (fun one => do
        let e ← «copy».«fieldExpr» one
        «copy».«onlyRead» e name) = some (.ok true) := by simpa [bind_pure] using onlyAll
    rw [«copy».«apart».eq_def] at hstep
    rw [bind_ok] at hstep
    obtain ⟨before, hbefore, hstep⟩ := hstep
    have hbefore := keptBefore_ok bindings at' 0 (by omega) (by unfold Trellis.length at beyond; simp only [Int.ofNat_eq_natCast] at beyond; omega) [] before hbefore
    simp only [List.nil_append, Int.toNat_zero, List.drop_zero] at hbefore
    rw [pure_bind, map_is _ (pre name) (fun f => prefixed_is name f), pure_bind, pure_bind, bind_ok] at hstep
    obtain ⟨next3, hn3, hstep⟩ := hstep
    have := add_ok _ _ _ hn3
    subst this
    rw [bind_ok] at hstep
    obtain ⟨rest, hrest, hstep⟩ := hstep
    obtain ⟨tail, htail, taken⟩ := readsAfter_ok name layout bindings (at' + 1) (by omega) [] rest hrest
    simp only [List.nil_append] at htail
    subst htail
    rw [← hpost] at taken
    rw [pure_bind, bind_ok] at hstep
    obtain ⟨_, _, hstep⟩ := hstep
    rw [bind_ok] at hstep
    obtain ⟨result', hresult, hstep⟩ := hstep
    cases (pure_ok _ _).mp hstep
    dsimp only at changed
    -- the bindings before the record are run the same either way
    have at_is : (at' + 1).toNat = at'.toNat + 1 := by omega
    have split : bindings = before ++ .«TFieldValue» name (.«TExpr» line kind none (.«TRecordValue» none vals layout)) :: post := by
      rw [hbefore, hpost, at_is, ← drop_of_get _ _ _ got, List.take_append_drop]
    have original' : letIn meaning bindings result outer = some (.ok (some value)) := original
    conv at original' => lhs; arg 2; rw [split]
    rw [letIn_append, bind_ok] at original'
    obtain ⟨start, hstart, original'⟩ := original'
    rw [List.append_assoc, letIn_append, hstart, ok_bind] at changed
    cases start with
    | none => cases (pure_ok _ _).mp original'
    | some env =>
    dsimp only at original' changed
    rw [letIn_cons, bind_ok] at original'
    obtain ⟨record, hrec, original'⟩ := original'
    dsimp only [fe, fn] at hrec original'
    cases record with
    | none => cases (pure_ok _ _).mp original'
    | some whole =>
    dsimp only at original'
    -- what the record was
    rw [«claims».«valueOf».eq_def] at hrec
    dsimp only at hrec
    simp only [map_fieldExpr, map_fieldName, pure_bind] at hrec
    rw [bind_ok] at hrec
    obtain ⟨found, hfound, hrec⟩ := hrec
    have hfound := valuesOf_ok meaning _ env 0 [] found (by omega) hfound
    simp only [Int.toNat_zero, List.drop_zero] at hfound
    cases found with
    | none => cases (pure_ok _ _).mp hrec
    | some vs =>
    dsimp only at hrec
    rw [bind_ok] at hrec
    obtain ⟨items, hitems, hrec⟩ := hrec
    cases (pure_ok _ _).mp hrec
    obtain ⟨len, item⟩ := map_get _ _ _ hitems
    -- and the fields get the same, bound one by one
    rw [letIn_append, bind_ok] at changed
    obtain ⟨mid, hmid, changed⟩ := changed
    have clean : ∀ f ∈ vals, ∃ R, «claims».«reads» (fe f) = some (.ok R) ∧ NoField name R := by
      have here := all_ok _ _ c5 _ (List.mem_of_getElem? got)
      rw [bind_ok] at here
      obtain ⟨L', hL', here⟩ := here
      rw [«claims».«namesIn».eq_def] at hL'
      dsimp only at hL'
      simp [bind_ok, pure_ok, map_ok] at hL'
      obtain ⟨N, hN, rfl⟩ := hL'
      have no := noField_of name _ (all_ok _ _ here)
      have no : NoField name N := noField_within _ _ _ no (fun x h => List.mem_cons_of_mem _ h)
      obtain ⟨⟨R, hR, noR⟩, _⟩ := names_ok name _ N hN no
      rw [«claims».«reads».eq_def] at hR
      dsimp only at hR
      rw [map_fieldExpr, pure_bind] at hR
      intro f hf
      obtain ⟨Re, hRe, sub⟩ := allReads_ok _ 0 (by omega) R hR (fe f) (by simpa using List.mem_map_of_mem hf)
      exact ⟨Re, hRe, noField_within _ _ _ noR sub⟩
    obtain ⟨vs', eq, count, mids⟩ := fields_bound meaning name env vals clean [] [] vs mid (by simp) hfound
      (by simpa using hmid)
    simp only [List.nil_append] at eq
    subst eq
    subst mids
    dsimp only at changed
    rw [List.append_nil] at changed
    have rel : Apart name layout items (env ++ [⟨name, .«Group» items⟩]) (env ++ fields name vals vs) := by
      refine ⟨by rw [look_snoc]; simp, fun i field v hf hv => ?_, len, fun other differs free => ?_⟩
      · have given := item i field v hf hv
        rw [bind_ok] at given
        obtain ⟨p, hp, given⟩ := given
        have inside := covered field (List.mem_of_getElem? hf)
        obtain ⟨_, at_p⟩ := place_ok _ _ 0 p (by omega) (by simpa using inside) hp
        have value_p := (index_ok _ _ _ given).2
        rw [List.getElem?_map] at at_p
        obtain ⟨f, hfp, named⟩ := Option.map_eq_some_iff.mp at_p
        rw [← named]
        exact look_fields name env vals vs written _ f v hfp value_p
      · rw [look_snoc, ite_eq_right (by simpa using fun e => differs e.symm), look_other]
        intro b hb same
        unfold fields at hb
        rw [List.zipWith_eq_zipWith_take_min] at hb
        obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hb
        rw [List.getElem_zipWith] at e
        subst e
        exact free _ same
    -- what comes after reads the fields as it read the record
    have named_later : ∀ f ∈ post, fn f ≠ name ∧ ∀ r, name ++ text "." ++ r ≠ fn f := by
      intro f hf
      have m : fn f ∈ post.map fn := List.mem_map_of_mem hf
      refine ⟨fun h => notLater (h ▸ m), fun r h => ?_⟩
      have member : f ∈ bindings := by rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hf)
      have here := all_ok _ _ c5 _ member
      rw [bind_ok] at here
      obtain ⟨L', hL', here⟩ := here
      rw [«claims».«namesIn».eq_def] at hL'
      cases f
      dsimp only at hL'
      simp [bind_ok, pure_ok, map_ok] at hL'
      obtain ⟨N, hN, rfl⟩ := hL'
      exact noField_of name _ (all_ok _ _ here) r (h ▸ List.mem_cons_self)
    have fine : ∀ f ∈ post, Fine name (fe f) ∧ fn f ≠ name ∧ ∀ r, name ++ text "." ++ r ≠ fn f := by
      intro f hf
      refine ⟨?_, named_later f hf⟩
      have member : f ∈ bindings := by rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hf)
      have here := all_ok _ _ c5 _ member
      rw [bind_ok] at here
      obtain ⟨L', hL', here⟩ := here
      rw [«claims».«namesIn».eq_def] at hL'
      have no := noField_of name _ (all_ok _ _ here)
      have checked := all_ok _ _ c6 f hf
      rw [fieldExpr_is, pure_bind, bind_ok] at checked
      obtain ⟨Ue, hUe, checked⟩ := checked
      rw [bind_ok] at checked
      obtain ⟨b1, hb1, checked⟩ := checked
      cases b1 with
      | true => simp [pure_ok] at checked
      | false =>
      simp only [Bool.not_false, ite_true] at checked
      rw [pure_bind, bind_ok] at checked
      obtain ⟨Ie, hIe, checked⟩ := checked
      rw [← map_eq_pure_bind] at checked
      have only := all_ok _ _ onlyAll f member
      rw [fieldExpr_is, pure_bind] at only
      cases f with
      | TFieldValue label value' =>
      dsimp only at hL'
      simp [bind_ok, pure_ok, map_ok] at hL'
      obtain ⟨N, hN, rfl⟩ := hL'
      obtain ⟨⟨R, hR, noR⟩, I', hI', noI'⟩ := names_ok name _ N hN
        (noField_within _ _ _ no (fun x h => List.mem_cons_of_mem _ h))
      dsimp only [fe] at hUe hIe only ⊢
      rw [hIe] at hI'
      cases hI'
      exact ⟨⟨R, hR, noR⟩, ⟨Ie, hIe, noI', lacks _ _ checked⟩,
        ⟨Ue, hUe, by simpa using has_ok _ name 0 (by omega) false hb1⟩, only⟩
    have finer : Fine name result := by
      obtain ⟨⟨R, hR, noR⟩, I', hI', noI'⟩ := names_ok name result L hL (noField_of name _ (all_ok _ _ c4))
      rw [hI] at hI'
      cases hI'
      exact ⟨⟨R, hR, noR⟩, ⟨I, hI, noI', c8⟩, ⟨U, hU, notU⟩, onlyResult⟩
    have := letIn_take meaning name layout items post _ result result' (fun f _ => takes meaning name layout items _)
      (takes meaning name layout items result) fine finer taken hresult _ _ rel (some value) worked
      original' changed
    exact this.symm
  all_goals
    exact Bool.noConfusion ((pure_ok _ _).mp hrecord)

theorem Proof.«claims».«takingApartKeepsValue».holds : Claim.«claims».«takingApartKeepsValue».holds := by
  intro meaning bindings result at' outer h
  rw [«claims».«takingApartKeepsValue».eq_def] at h
  dsimp only at h
  by_cases below : at' < 0
  · simp [below, bind_ok, pure_ok] at h
  by_cases beyond : at' ≥ Trellis.length bindings
  · simp [below, beyond, bind_ok, pure_ok] at h
  have low : 0 ≤ at' := by omega
  simp only [below, beyond, decide_false, Bool.false_eq_true, ite_false, pure_bind] at h
  rw [bind_ok] at h
  obtain ⟨record, hrecord, h⟩ := h
  cases record with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  rw [bind_ok] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp [pure_ok] at h
  | some value =>
  dsimp only at h
  rw [bind_ok] at h
  obtain ⟨next, hstep, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨worked, hw, hsame⟩ := h
  have := takes_step meaning bindings result at' outer low beyond hrecord value ho next hstep worked hw
  subst this
  exact same_self _ hsame

/-! A path read where the name bound to it was. -/

abbrev putAll (name : Text) (path : TE) (es : List TE) : M (List TE) :=
  Trellis.map (m := M) es (fun one => do pure (← «copy».«put» one name path))

theorem putAll_cons (name : Text) (path e : TE) (es es' : List TE)
    (h : putAll name path (e :: es) = some (.ok es')) :
    ∃ b bs, «copy».«put» e name path = some (.ok b) ∧ putAll name path es = some (.ok bs) ∧ es' = b :: bs := by
  unfold putAll Trellis.map at h ⊢
  rw [List.mapM_cons] at h
  simp [bind_ok, pure_ok, map_ok] at h
  obtain ⟨b, hb, bs, hbs, h⟩ := h
  exact ⟨b, bs, hb, by simpa using hbs, h.symm⟩

theorem putAll_one (name : Text) (path a b : TE) (h : «copy».«put» a name path = some (.ok b)) :
    putAll name path [a] = some (.ok [b]) := by
  unfold putAll Trellis.map
  simp [List.mapM_cons, bind_ok, pure_ok, map_ok, h]

theorem putAll_two (name : Text) (path a b c d : TE) (h : «copy».«put» a name path = some (.ok b))
    (i : «copy».«put» c name path = some (.ok d)) : putAll name path [a, c] = some (.ok [b, d]) := by
  unfold putAll Trellis.map
  simp [List.mapM_cons, bind_ok, pure_ok, map_ok, h, i]

theorem putField_ok (name : Text) (path : TE) (f g : Field)
    (h : «copy».«putField» f name path = some (.ok g)) :
    fn g = fn f ∧ «copy».«put» (fe f) name path = some (.ok (fe g)) := by
  cases f
  rw [«copy».«putField».eq_def] at h
  simp [bind_ok, pure_ok, map_ok] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨rfl, hb⟩

theorem fields_put (name : Text) (path : TE) (vals vals' : List Field)
    (h : Trellis.map (m := M) vals (fun one => do pure (← «copy».«putField» one name path)) =
      some (.ok vals')) :
    vals'.map fn = vals.map fn ∧ putAll name path (vals.map fe) = some (.ok (vals'.map fe)) := by
  unfold putAll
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
    obtain ⟨label, value⟩ := putField_ok _ _ _ _ hg
    refine ⟨by simp [label, names], ?_⟩
    simp [List.mapM_cons, bind_ok, pure_ok, map_ok, value, all]

/-- `name` stands for what the path gives, and every other name for what it did. -/
def Pathed (name : Text) (u : Value) (read : List Text) (at' whole parts : List Named) : Prop :=
  look whole name = some u ∧ (∀ other, other ≠ name → look parts other = look whole other) ∧
    ∀ n ∈ read, look parts n = look at' n

/-- A small expression with the path put where `name` was read works out what it did. -/
def Puts (m : Meaning) (name : Text) (path : TE) (u : Value) (read : List Text) (start : List Named)
    (e : TE) : Prop :=
  ∀ (whole parts : List Named) (e' : TE) (k : Int) (x y : Option Value),
    Pathed name u read start whole parts → «copy».«size» e = some (.ok (some k)) →
    «copy».«put» e name path = some (.ok e') →
    «claims».«valueOf» m e whole = some (.ok x) → «claims».«valueOf» m e' parts = some (.ok y) → x = y

theorem values_put (m : Meaning) (name : Text) (path : TE) (u : Value) (read : List Text)
    (start : List Named) (es es' : List TE) (ih : ∀ e ∈ es, Puts m name path u read start e)
    (small : Small es) (putting : putAll name path es = some (.ok es'))
    (whole parts : List Named) (rel : Pathed name u read start whole parts)
    (done : List Value) (x y : Option (List Value))
    (hx : values m whole es done = some (.ok x)) (hy : values m parts es' done = some (.ok y)) : x = y := by
  induction es generalizing es' done with
  | nil =>
    simp [putAll, Trellis.map, pure_ok] at putting
    subst putting
    rw [values, pure_ok] at hx hy
    rw [← hx, ← hy]
  | cons e es more =>
    obtain ⟨b, bs, hb, hbs, rfl⟩ := putAll_cons _ _ _ _ _ putting
    rw [values, bind_ok] at hx hy
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨c, hc, hy⟩ := hy
    obtain ⟨k, hk⟩ := small e (.head _)
    have := ih e (.head _) whole parts b k a c rel hk hb ha hc
    subst this
    cases a with
    | none => rw [pure_ok] at hx hy; rw [← hx, ← hy]
    | some v =>
      exact more bs (fun e h => ih e (.tail _ h)) (fun e h => small e (.tail _ h)) hbs _ hx hy

theorem applied_put (m : Meaning) (name : Text) (path : TE) (u : Value) (read : List Text)
    (start : List Named) (op : «claims».«Op») (es es' : List TE)
    (ih : ∀ e ∈ es, Puts m name path u read start e) (small : Small es)
    (putting : putAll name path es = some (.ok es'))
    (whole parts : List Named) (rel : Pathed name u read start whole parts) (x y : Option Value)
    (hx : «claims».«applied» m op es whole = some (.ok x))
    (hy : «claims».«applied» m op es' parts = some (.ok y)) : x = y := by
  obtain ⟨a, ha, hx⟩ := applied_ok _ _ _ _ _ hx
  obtain ⟨b, hb, hy⟩ := applied_ok _ _ _ _ _ hy
  have := values_put m name path u read start es es' ih small putting whole parts rel [] a b ha hb
  subst this
  rw [hx] at hy
  cases hy; rfl

theorem puts (m : Meaning) (name : Text) (path : TE) (u : Value) (read : List Text) (start : List Named)
    (hread : «claims».«reads» path = some (.ok read))
    (hpath : «claims».«valueOf» m path start = some (.ok (some u)))
    (e : TE) : Puts m name path u read start e := by
  induction n : sizeOf e using Nat.strongRecOn generalizing e with
  | _ size ih =>
    subst n
    have smaller : ∀ e' : TE, sizeOf e' < sizeOf e → Puts m name path u read start e' :=
      fun e' h => ih _ h e' rfl
    clear ih
    intro whole parts e' k x y rel hk hn hx hy
    obtain ⟨line, kind, coercion, node⟩ := e
    rw [«copy».«size».eq_def] at hk
    dsimp only at hk
    rw [«copy».«put».eq_def] at hn
    dsimp only at hn
    cases coercion with
    | some c => simp [bind_ok, pure_ok] at hk
    | none =>
      by_cases isName : node = .«TLocal» name
      · subst isName
        dsimp only at hn
        simp [pure_ok, bind_ok] at hn
        subst hn
        rw [«claims».«valueOf».eq_def] at hx; dsimp only at hx
        have hx := local_ok whole name x (by simpa using hx)
        rw [rel.1] at hx
        rw [hx]
        exact (agrees m path parts start read y (some u) hread rel.2.2 hy hpath).symm
      by_cases isLocal : ∃ v, node = .«TLocal» v
      · obtain ⟨v, rfl⟩ := isLocal
        have other : v ≠ name := fun e => isName (by rw [e])
        dsimp only at hn
        have no : (v == name) = false := by simpa using other
        simp [no, pure_ok, bind_ok] at hn
        subst hn
        rw [«claims».«valueOf».eq_def] at hx hy; dsimp only at hx hy
        have hx := local_ok whole v x (by simpa using hx)
        have hy := local_ok parts v y (by simpa using hy)
        rw [hx, hy, rel.2.1 v other]
      have hn' : («copy».«putNode» node name path >>= fun r =>
          pure (.«TExpr» line kind none r)) = some (.ok e') := by
        cases node <;> first | exact hn | exact absurd ⟨_, rfl⟩ isLocal
      rw [bind_ok] at hn'
      obtain ⟨node', hn, hn'⟩ := hn'
      cases (pure_ok _ _).mp hn'
      clear hn'
      cases node
      all_goals
        rw [«claims».«valueOf».eq_def] at hx
        rw [«copy».«putNode».eq_def] at hn
        dsimp only at hk hn hx
      case TLocal => exact absurd ⟨_, rfl⟩ isLocal
      case TInt =>
        cases (pure_ok _ _).mp hn
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        rw [hx] at hy; cases hy; rfl
      case TNum =>
        cases (pure_ok _ _).mp hn
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        rw [hx] at hy; cases hy; rfl
      case TStr =>
        cases (pure_ok _ _).mp hn
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        rw [hx] at hy; cases hy; rfl
      case TBool =>
        cases (pure_ok _ _).mp hn
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        rw [hx] at hy; cases hy; rfl
      case TNullary =>
        cases (pure_ok _ _).mp hn
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        rw [hx] at hy; cases hy; rfl
      case TField record offset _ =>
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨b, hb, rfl⟩ := hn
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        rw [bind_ok] at hx hy
        obtain ⟨a, ha, hx⟩ := hx
        obtain ⟨c, hc, hy⟩ := hy
        obtain ⟨kr, hkr⟩ := sizes_small _ _ hk record (by simp)
        have := smaller record (by simp; omega) whole parts b kr a c rel hkr hb ha hc
        subst this
        rw [hx] at hy; cases hy; rfl
      case TNot operand _ =>
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨b, hb, rfl⟩ := hn
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        refine applied_put m name path u read start _ [operand] [b] (fun e h => smaller e ?_)
          (sizes_small _ _ hk) (putAll_one _ _ _ _ hb) whole parts rel x y hx hy
        simp at h; subst h; simp; omega
      case TNegate operand _ =>
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨b, hb, rfl⟩ := hn
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        refine applied_put m name path u read start _ [operand] [b] (fun e h => smaller e ?_)
          (sizes_small _ _ hk) (putAll_one _ _ _ _ hb) whole parts rel x y hx hy
        simp at h; subst h; simp; omega
      case TLiteral operand _ =>
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨b, hb, rfl⟩ := hn
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        refine applied_put m name path u read start _ [operand] [b] (fun e h => smaller e ?_)
          (sizes_small _ _ hk) (putAll_one _ _ _ _ hb) whole parts rel x y hx hy
        simp at h; subst h; simp; omega
      case TIndex items at' _ =>
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨b, hb, d, hd, rfl⟩ := hn
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        refine applied_put m name path u read start _ [items, at'] [b, d] (fun e h => smaller e ?_)
          (sizes_small _ _ hk) (putAll_two _ _ _ _ _ _ hb hd) whole parts rel x y hx hy
        simp at h; rcases h with rfl | rfl <;> simp <;> omega
      case TConstruct constructor args _ =>
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨args', hargs, rfl⟩ := hn
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        refine applied_put m name path u read start _ args args' (fun e h => smaller e ?_)
          (sizes_small _ _ hk) (by simpa [putAll, bind_pure] using hargs) whole parts rel x y hx hy
        have := List.sizeOf_lt_of_mem h; simp; omega
      case TBinary operator left right about _ =>
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨b, hb, d, hd, rfl⟩ := hn
        have small := sizes_small _ _ hk
        obtain ⟨kl, hkl⟩ := small left (by simp)
        obtain ⟨kr, hkr⟩ := small right (by simp)
        have al : Puts m name path u read start left := smaller left (by simp; omega)
        have ar : Puts m name path u read start right := smaller right (by simp; omega)
        have ux := binary_is m line kind none operator left right about whole
        have uy := binary_is m line kind none operator b d about parts
        rw [«claims».«valueOf».eq_def] at ux
        dsimp only at ux
        rw [ux] at hx
        rw [uy] at hy
        split at hx
        · rename_i short
          rw [ite_eq_left short, bind_ok] at hy
          rw [bind_ok] at hx
          obtain ⟨v, hv, hx⟩ := hx
          obtain ⟨w, hw, hy⟩ := hy
          have := al whole parts b kl v w rel hkl hb hv hw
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
                exact ar whole parts d kr x y rel hkr hd hx hy
        · rename_i long
          rw [ite_eq_right long] at hy
          refine applied_put m name path u read start _ [left, right] [b, d] (fun e h => ?_) small
            (putAll_two _ _ _ _ _ _ hb hd) whole parts rel x y hx hy
          simp at h; rcases h with rfl | rfl <;> assumption
      case TChoose condition yes no _ =>
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨c', hc', y', hy', n', hn', rfl⟩ := hn
        have small := sizes_small _ _ hk
        obtain ⟨kc, hkc⟩ := small condition (by simp)
        obtain ⟨ky, hky⟩ := small yes (by simp)
        obtain ⟨kn, hkn⟩ := small no (by simp)
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        rw [bind_ok] at hx hy
        obtain ⟨v, hv, hx⟩ := hx
        obtain ⟨w, hw, hy⟩ := hy
        have := smaller condition (by simp; omega) whole parts c' kc v w rel hkc hc' hv hw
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
            · exact smaller no (by simp; omega) whole parts n' kn x y rel hkn hn' hx hy
            · exact smaller yes (by simp; omega) whole parts y' ky x y rel hky hy' hx hy
      case TRecordValue spread vals layout _ =>
        simp only [map_fieldExpr, map_fieldName, pure_bind] at hx hk
        simp [bind_ok, pure_ok, map_ok] at hn
        obtain ⟨spread', hs, vals', hv, rfl⟩ := hn
        obtain ⟨names, all⟩ := fields_put name path vals vals' (by simpa [bind_pure] using hv)
        rw [«claims».«valueOf».eq_def] at hy; dsimp only at hy
        simp only [map_fieldExpr, map_fieldName, pure_bind, names] at hy
        have fields : ∀ e ∈ vals.map fe, Puts m name path u read start e := by
          intro e h
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
          have := field_smaller f vals hf
          exact smaller _ (by simp; omega)
        cases spread with
        | none =>
          cases (pure_ok _ _).mp hs
          dsimp only at hx hy hk
          try simp only [pure_bind] at hk
          rw [bind_ok] at hx hy
          obtain ⟨a, ha, hx⟩ := hx
          obtain ⟨c, hc, hy⟩ := hy
          have := values_put m name path u read start _ _ fields
            (sizes_small _ _ (by simpa [bind_pure] using hk)) all whole parts rel [] a c
            (by simpa using valuesOf_ok m _ whole 0 [] a (by omega) ha)
            (by simpa using valuesOf_ok m _ parts 0 [] c (by omega) hc)
          subst this
          rw [hx] at hy; cases hy; rfl
        | some base =>
          rw [map_ok] at hs
          obtain ⟨base', hb, rfl⟩ := hs
          dsimp only at hx hy hk
          try simp only [pure_bind] at hk
          have small : Small (base :: vals.map fe) := sizes_small _ _ (by simpa [bind_pure] using hk)
          refine applied_put m name path u read start _ (base :: vals.map fe) (base' :: vals'.map fe)
            (fun e h => ?_) small ?_ whole parts rel x y (by simpa using hx) (by simpa using hy)
          · rcases List.mem_cons.mp h with rfl | h
            · exact smaller _ (by simp; omega)
            · exact fields e h
          · unfold putAll Trellis.map at all ⊢
            simp [List.mapM_cons, bind_ok, pure_ok, map_ok, hb, all]
      all_goals exact absurd ((pure_ok _ _).mp hk) nofun

/-- Putting the path where `name` is not read changes nothing. -/
theorem put_nothing (name : Text) (path : TE) (e : TE) :
    ∀ (e' : TE) (R : List Text), «claims».«reads» e = some (.ok R) → name ∉ R →
      «copy».«put» e name path = some (.ok e') → e' = e := by
  induction n : sizeOf e using Nat.strongRecOn generalizing e with
  | _ size ih =>
    subst n
    intro e' R hR no hn
    have same : ∀ (c c' : TE), sizeOf c < sizeOf e → (∃ Rc, «claims».«reads» c = some (.ok Rc) ∧ ∀ n ∈ Rc, n ∈ R) →
        «copy».«put» c name path = some (.ok c') → c' = c := by
      intro c c' small ⟨Rc, hc, sub⟩ h
      exact ih _ small c rfl c' Rc hc (fun h => no (sub _ h)) h
    clear ih
    have sames : ∀ (es es' : List TE), (∀ c ∈ es, sizeOf c < sizeOf e) → Within es R →
        putAll name path es = some (.ok es') → es' = es := by
      intro es
      induction es with
      | nil =>
        intro es' _ _ h
        simp [putAll, Trellis.map, pure_ok] at h
        exact h
      | cons c rest more =>
        intro es' small sub h
        obtain ⟨b, bs, hb, hbs, rfl⟩ := putAll_cons _ _ _ _ _ h
        rw [same c b (small c (.head _)) (sub c (.head _)) hb,
          more bs (fun c h => small c (.tail _ h)) (fun c h => sub c (.tail _ h)) hbs]
    have fieldsSame : ∀ (vals vals' : List Field), (∀ f ∈ vals, sizeOf (fe f) < sizeOf e) →
        Within (vals.map fe) R →
        Trellis.map (m := M) vals (fun one => do pure (← «copy».«putField» one name path)) =
          some (.ok vals') → vals' = vals := by
      intro vals
      induction vals with
      | nil =>
        intro vals' _ _ h
        simp [Trellis.map, pure_ok] at h
        exact h
      | cons f rest more =>
        intro vals' small sub h
        unfold Trellis.map at h more
        rw [List.mapM_cons] at h
        simp [bind_ok, pure_ok, map_ok] at h
        obtain ⟨g, hg, gs, hgs, rfl⟩ := h
        have first : g = f := by
          obtain ⟨label, value⟩ := putField_ok _ _ _ _ hg
          have := same (fe f) (fe g) (small f (.head _)) (sub _ (by simp)) value
          cases f; cases g
          simp [fn, fe] at label this
          rw [label, this]
        rw [first, more gs (fun f h => small f (.tail _ h)) (fun c h => sub c (List.mem_cons_of_mem _ h))
          (by simpa using hgs)]
    obtain ⟨line, kind, coercion, node⟩ := e
    rw [«copy».«put».eq_def] at hn
    dsimp only at hn
    by_cases isLocal : ∃ v, node = .«TLocal» v
    · obtain ⟨v, rfl⟩ := isLocal
      rw [«claims».«reads».eq_def] at hR; dsimp only at hR
      cases (pure_ok _ _).mp hR
      have no : (v == name) = false := by simpa using fun e : v = name => ‹name ∉ [v]› (by simp [e])
      dsimp only at hn
      simp [no, pure_ok, bind_ok] at hn
      exact hn.symm
    have hn' : («copy».«putNode» node name path >>= fun r => pure (.«TExpr» line kind coercion r)) =
        some (.ok e') := by
      cases node <;> first | exact hn | exact absurd ⟨_, rfl⟩ isLocal
    rw [bind_ok] at hn'
    obtain ⟨node', hn, hn'⟩ := hn'
    cases (pure_ok _ _).mp hn'
    clear hn'
    congr 1
    cases node
    all_goals
      rw [«claims».«reads».eq_def] at hR
      rw [«copy».«putNode».eq_def] at hn
      dsimp only at hR hn
    case TNot c _ =>
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨b, hb, rfl⟩ := hn
      rw [same c b (by simp; omega) ⟨R, hR, fun _ h => h⟩ hb]
    case TNegate c _ =>
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨b, hb, rfl⟩ := hn
      rw [same c b (by simp; omega) ⟨R, hR, fun _ h => h⟩ hb]
    case TLiteral c _ =>
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨b, hb, rfl⟩ := hn
      rw [same c b (by simp; omega) ⟨R, hR, fun _ h => h⟩ hb]
    case TLocal => exact absurd ⟨_, rfl⟩ isLocal
    case TField c offset _ =>
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨b, hb, rfl⟩ := hn
      rw [same c b (by simp; omega) ⟨R, hR, fun _ h => h⟩ hb]
    case TIndex c d _ =>
      simp [bind_ok, pure_ok, map_ok] at hn hR
      obtain ⟨b, hb, b', hb', rfl⟩ := hn
      obtain ⟨Ra, ha, Rb, hb2, rfl⟩ := hR
      rw [same c b (by simp; omega) ⟨Ra, ha, fun _ h => List.mem_append_left _ h⟩ hb,
        same d b' (by simp; omega) ⟨Rb, hb2, fun _ h => List.mem_append_right _ h⟩ hb']
    case TBinary operator c d about _ =>
      simp [bind_ok, pure_ok, map_ok] at hn hR
      obtain ⟨b, hb, b', hb', rfl⟩ := hn
      obtain ⟨Ra, ha, Rb, hb2, rfl⟩ := hR
      rw [same c b (by simp; omega) ⟨Ra, ha, fun _ h => List.mem_append_left _ h⟩ hb,
        same d b' (by simp; omega) ⟨Rb, hb2, fun _ h => List.mem_append_right _ h⟩ hb']
    case TChoose c d f _ =>
      simp [bind_ok, pure_ok, map_ok] at hn hR
      obtain ⟨b, hb, b', hb', b'', hb'', rfl⟩ := hn
      obtain ⟨Ra, ha, Rb, hb2, Rc, hc, rfl⟩ := hR
      rw [same c b (by simp; omega) ⟨Ra, ha, fun _ h => List.mem_append_left _ h⟩ hb,
        same d b' (by simp; omega) ⟨Rb, hb2, fun _ h => List.mem_append_right _ (List.mem_append_left _ h)⟩ hb',
        same f b'' (by simp; omega) ⟨Rc, hc, fun _ h => List.mem_append_right _ (List.mem_append_right _ h)⟩ hb'']
    case TConstruct constructor args _ =>
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨args', hargs, rfl⟩ := hn
      rw [sames args args' (fun c h => by have := List.sizeOf_lt_of_mem h; simp; omega)
        (fun c h => allReads_ok args 0 (by omega) R hR c (by simpa using h))
        (by simpa [putAll, bind_pure] using hargs)]
    case TDirect =>
      simp [bind_ok, pure_ok, map_ok] at hn
      exact hn.symm
    case TRecordValue spread vals layout _ =>
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨spread', hs, vals', hv, rfl⟩ := hn
      have small : ∀ f ∈ vals, sizeOf (fe f) < sizeOf (typed.TExpr.TExpr line kind coercion
          (typed.TNode.TRecordValue spread vals layout)) := fun f h => by
        have := field_smaller f vals h; simp; omega
      cases spread with
      | none =>
        cases (pure_ok _ _).mp hs
        dsimp only at hR
        rw [map_fieldExpr, pure_bind] at hR
        try rw [bind_pure] at hR
        rw [fieldsSame vals vals' small (fun c h => allReads_ok _ 0 (by omega) R hR c (by simpa using h))
          (by simpa [bind_pure] using hv)]
      | some base =>
        rw [map_ok] at hs
        obtain ⟨base', hb, rfl⟩ := hs
        dsimp only at hR
        rw [bind_ok] at hR
        obtain ⟨Rb, hRb, hR⟩ := hR
        rw [map_fieldExpr, pure_bind, bind_ok] at hR
        obtain ⟨Rv, hRv, hR⟩ := hR
        cases (pure_ok _ _).mp hR
        rw [same base base' (by simp; omega) ⟨Rb, hRb, fun _ h => List.mem_append_left _ h⟩ hb,
          fieldsSame vals vals' small (fun c h => by
            obtain ⟨Re, hRe, sub⟩ := allReads_ok _ 0 (by omega) Rv hRv c (by simpa using h)
            exact ⟨Re, hRe, fun n h => List.mem_append_right _ (sub n h)⟩)
          (by simpa [bind_pure] using hv)]
    case TLetIn bindings result _ =>
      simp [bind_ok, pure_ok, map_ok] at hn
      obtain ⟨bindings', hbs, result', hr, rfl⟩ := hn
      try dsimp only at hR
      rw [map_fieldExpr, pure_bind, bind_ok] at hR
      obtain ⟨Rv, hRv, hR⟩ := hR
      rw [bind_ok] at hR
      obtain ⟨Rr, hRr, hR⟩ := hR
      cases (pure_ok _ _).mp hR
      rw [fieldsSame bindings bindings' (fun f h => by have := field_smaller f bindings h; simp; omega)
          (fun c h => by
            obtain ⟨Re, hRe, sub⟩ := allReads_ok _ 0 (by omega) Rv hRv c (by simpa using h)
            exact ⟨Re, hRe, fun n h => List.mem_append_left _ (sub n h)⟩)
          (by simpa [bind_pure] using hbs),
        same result result' (by simp; omega) ⟨Rr, hRr, fun _ h => List.mem_append_right _ h⟩ hr]
    all_goals (cases (pure_ok _ _).mp hn; rfl)

theorem withoutBinding_ok (bs : List Field) (skipped : Nat) (name : Text) (path : TE) (at' : Int)
    (low : 0 ≤ at') (done r : List Field)
    (h : «copy».«withoutBinding» bs skipped name path at' done = some (.ok r)) :
    ∃ tail, r = done ++ tail ∧
      Trellis.map (m := M)
        (if at'.toNat ≤ skipped then (bs.take skipped).drop at'.toNat ++ bs.drop (skipped + 1)
          else bs.drop at'.toNat)
        (fun one => do pure (← «copy».«putField» one name path)) = some (.ok tail) := by
  induction n : bs.length - at'.toNat generalizing at' done with
  | zero =>
    rw [«copy».«withoutBinding».eq_def] at h
    have high : at' ≥ Trellis.length bs := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, pure_ok] at h
    refine ⟨[], by simp [h], ?_⟩
    have empty : (if at'.toNat ≤ skipped then (bs.take skipped).drop at'.toNat ++ bs.drop (skipped + 1)
        else bs.drop at'.toNat) = [] := by
      split
      · rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.drop_eq_nil_of_le (by omega)]
        rfl
      · rw [List.drop_eq_nil_of_le (by omega)]
    rw [empty]; rfl
  | succ k ih =>
    rw [«copy».«withoutBinding».eq_def] at h
    have high : ¬ at' ≥ Trellis.length bs := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have inside : at'.toNat < bs.length := by omega
    by_cases here : at' = (skipped : Int)
    · have far : ¬ Trellis.length bs ≤ (skipped : Int) := by rw [← here]; omega
      simp [high, here, far, bind_ok, pure_ok, map_ok] at h
      obtain ⟨next, hn, h⟩ := h
      have := add_ok _ _ _ hn
      subst this
      obtain ⟨tail, eq, mapped⟩ := ih (skipped + 1) (by omega) done h (by omega)
      refine ⟨tail, eq, ?_⟩
      have at_is : at'.toNat = skipped := by omega
      have next_is : ((skipped : Int) + 1).toNat = skipped + 1 := by omega
      rw [next_is, ite_eq_right (by omega)] at mapped
      rw [ite_eq_left (by omega), at_is, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
      exact mapped
    · simp [high, here, bind_ok, pure_ok, map_ok] at h
      obtain ⟨f, hf, g, hg, next, hn, h⟩ := h
      have := add_ok _ _ _ hn
      subst this
      obtain ⟨tail, rfl, mapped⟩ := ih (at' + 1) (by omega) _ h (by omega)
      refine ⟨g :: tail, by simp, ?_⟩
      have next_is : (at' + 1).toNat = at'.toNat + 1 := by omega
      have got := (index_ok _ _ _ hf).2
      have other : at'.toNat ≠ skipped := by omega
      have shape : (if at'.toNat ≤ skipped then (bs.take skipped).drop at'.toNat ++ bs.drop (skipped + 1)
          else bs.drop at'.toNat) = f :: (if (at' + 1).toNat ≤ skipped
            then (bs.take skipped).drop (at' + 1).toNat ++ bs.drop (skipped + 1)
            else bs.drop (at' + 1).toNat) := by
        rw [next_is]
        by_cases before : at'.toNat ≤ skipped
        · have : (bs.take skipped)[at'.toNat]? = some f := by
            rw [List.getElem?_take_of_lt (by omega)]; exact got
          rw [ite_eq_left before, ite_eq_left (by omega), drop_of_get _ _ _ this]
          rfl
        · rw [ite_eq_right before, ite_eq_right (by omega), drop_of_get _ _ _ got]
      rw [shape]
      unfold Trellis.map at mapped ⊢
      rw [List.mapM_cons]
      simp [bind_ok, pure_ok, map_ok, hg]
      simpa [bind_pure] using mapped

theorem bindingsBefore_ok (bs : List Field) (stop at' : Int) (low : 0 ≤ at') (within : stop ≤ bs.length)
    (done r : List Field) (h : «claims».«bindingsBefore» bs stop at' done = some (.ok r)) :
    r = done ++ (bs.take stop.toNat).drop at'.toNat := by
  induction n : (stop - at').toNat generalizing at' done with
  | zero =>
    rw [«claims».«bindingsBefore».eq_def] at h
    have high : at' ≥ stop := by omega
    simp [high, pure_ok] at h
    rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
    simp [← h]
  | succ k ih =>
    rw [«claims».«bindingsBefore».eq_def] at h
    have high : ¬ at' ≥ stop := by omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨next, hn, f, hf, h⟩ := h
    have := add_ok _ _ _ hn
    subst this
    have got := (index_ok _ _ _ hf).2
    have : (bs.take stop.toNat)[at'.toNat]? = some f := by
      rw [List.getElem?_take_of_lt (by omega)]; exact got
    rw [drop_of_get _ _ _ this, ih (at' + 1) (by omega) _ h (by omega),
      show (at' + 1).toNat = at'.toNat + 1 by omega]
    simp

theorem steady_ok (bs : List Field) (at' : Int) (low : 0 ≤ at')
    (h : «copy».«steady» bs at' = some (.ok true)) : Small ((bs.drop at'.toNat).map fe) := by
  induction n : bs.length - at'.toNat generalizing at' with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; exact nofun
  | succ k ih =>
    rw [«copy».«steady».eq_def] at h
    have high : ¬ at' ≥ Trellis.length bs := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, bind_ok, pure_ok, map_ok] at h
    obtain ⟨f, hf, e, he, o, ho, h⟩ := h
    rw [fieldExpr_is, pure_ok] at he
    subst he
    cases o with
    | none => simp [pure_ok] at h
    | some size =>
      simp [bind_ok, pure_ok, map_ok] at h
      obtain ⟨next, hn, h⟩ := h
      have := add_ok _ _ _ hn
      subst this
      rw [drop_of_get _ _ _ (index_ok _ _ _ hf).2]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨size, ho⟩
      · have := ih (at' + 1) (by omega) h (by omega)
        rw [show (at' + 1).toNat = at'.toNat + 1 by omega] at this
        exact this x hx

/-- The bindings after a path's, with the path put where its name was read. -/
theorem letIn_put (m : Meaning) (name : Text) (path : TE) (u : Value) (read : List Text)
    (start : List Named) (hread : «claims».«reads» path = some (.ok read))
    (hpath : «claims».«valueOf» m path start = some (.ok (some u)))
    (bs bs' : List Field) (result result' : TE) (k : Int)
    (small : Small (bs.map fe)) (smaller : «copy».«size» result = some (.ok (some k)))
    (fresh : ∀ f ∈ bs, fn f ≠ name ∧ fn f ∉ read)
    (putting : Trellis.map (m := M) bs (fun one => do pure (← «copy».«putField» one name path)) =
      some (.ok bs'))
    (pr : «copy».«put» result name path = some (.ok result'))
    (whole parts : List Named) (rel : Pathed name u read start whole parts) (x y : Option Value)
    (hx : letIn m bs result whole = some (.ok x)) (hy : letIn m bs' result' parts = some (.ok y)) : x = y := by
  induction bs generalizing bs' whole parts with
  | nil =>
    simp [Trellis.map, pure_ok] at putting
    subst putting
    exact puts m name path u read start hread hpath result whole parts result' k x y rel smaller pr hx hy
  | cons f rest more =>
    unfold Trellis.map at putting more
    rw [List.mapM_cons] at putting
    simp [bind_ok, pure_ok, map_ok] at putting
    obtain ⟨g, hg, gs, hgs, rfl⟩ := putting
    obtain ⟨label, value⟩ := putField_ok _ _ _ _ hg
    rw [letIn_cons, bind_ok] at hx hy
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    obtain ⟨kf, hkf⟩ := small (fe f) (by simp)
    have := puts m name path u read start hread hpath (fe f) whole parts (fe g) kf a b rel hkf value ha hb
    subst this
    cases a with
    | none => rw [pure_ok] at hx hy; rw [← hx, ← hy]
    | some v =>
      dsimp only at hx hy
      rw [label] at hy
      obtain ⟨other, free⟩ := fresh f (.head _)
      refine more gs (fun e h => small e (List.mem_cons_of_mem _ h)) (fun f h => fresh f (.tail _ h))
        (by simpa using hgs) (whole ++ [⟨fn f, v⟩]) (parts ++ [⟨fn f, v⟩]) ⟨?_, fun o ho => ?_, fun n hn => ?_⟩
        hx hy
      · rw [look_snoc, ite_eq_right (by simpa using other)]; exact rel.1
      · rw [look_snoc, look_snoc, rel.2.1 o ho]
      · rw [look_snoc, ite_eq_right (by simpa using fun e : fn f = n => free (e ▸ hn))]
        exact rel.2.2 n hn

/-- Bindings that do not read the name are left as they were. -/
theorem put_elsewhere (name : Text) (path : TE) (first : List Field)
    (each : ∀ f ∈ first, (do
      let e ← «copy».«fieldExpr» f
      let r ← «claims».«reads» e
      let h ← «claims».«has» r name 0
      pure (!h) : M Bool) = some (.ok true)) (first' : List Field)
    (h : Trellis.map (m := M) first (fun one => do pure (← «copy».«putField» one name path)) =
      some (.ok first')) : first' = first := by
  induction first generalizing first' with
  | nil =>
    simp [Trellis.map, pure_ok] at h
    exact h
  | cons f rest more =>
    unfold Trellis.map at h more
    rw [List.mapM_cons] at h
    simp [bind_ok, pure_ok, map_ok] at h
    obtain ⟨g, hg, gs, hgs, rfl⟩ := h
    have one := each f (.head _)
    rw [fieldExpr_is, pure_bind, bind_ok] at one
    obtain ⟨R, hR, one⟩ := one
    have no := lacks R name (by simpa [map_ok, bind_ok, pure_ok] using one)
    obtain ⟨label, value⟩ := putField_ok _ _ _ _ hg
    have := put_nothing name path (fe f) (fe g) R hR no value
    have same : g = f := by
      cases f; cases g
      simp [fn, fe] at label this
      rw [label, this]
    rw [same, more (fun x h => each x (.tail _ h)) gs (by simpa using hgs)]

theorem path_step (meaning : Meaning) (bindings : List Field) (result : TE) (at' : Int)
    (outer : List Named) (low : 0 ≤ at') (beyond : ¬ at' ≥ Trellis.length bindings)
    (hyes : «claims».«isPathToReplace» bindings result at' = some (.ok true)) (value : Value)
    (ho : «claims».«within» meaning bindings 0 result outer = some (.ok (some value)))
    (next : «record at bindings result» Int (List Field) TE)
    (hstep : «copy».«step» bindings result at' = some (.ok next)) (worked : Option Value)
    (hw : «claims».«within» meaning next.«bindings» 0 next.«result» outer = some (.ok worked)) :
    worked = some value := by
  have hassumed := hyes
  have original := within_ok meaning bindings result 0 outer _ (by omega) ho
  have changed := within_ok meaning next.«bindings» next.«result» 0 outer _ (by omega) hw
  simp only [Int.toNat_zero, List.drop_zero] at original changed
  have kept : next.«bindings» = bindings → next.«result» = result → worked = some value := by
    intro a b
    rw [a, b, original] at changed
    cases changed; rfl
  rw [«copy».«step».eq_def] at hstep
  dsimp only at hstep
  rw [bind_ok] at hstep
  obtain ⟨plus, _, hstep⟩ := hstep
  rw [pure_bind, bind_ok] at hstep
  obtain ⟨binding, hb, hstep⟩ := hstep
  have got := (index_ok _ _ _ hb).2
  rw [«claims».«isPathToReplace».eq_def, hb, ok_bind] at hassumed
  obtain ⟨name, ⟨line, kind, coercion, node⟩⟩ := binding
  dsimp only at hassumed hstep
  cases node
  all_goals dsimp only at hassumed hstep
  case TField target offset =>
    generalize hpathIs : typed.TExpr.TExpr line kind coercion (.TField target offset) = path at hassumed hstep got
    -- what was assumed of the path and of the bindings around it
    rw [bind_ok] at hassumed
    obtain ⟨next1, hn1, hassumed⟩ := hassumed
    have := add_ok _ _ _ hn1
    subst this
    rw [bind_ok] at hassumed
    obtain ⟨after', hafter, hassumed⟩ := hassumed
    have after_is := bindingsAfter_ok _ _ (by omega) _ _ hafter
    rw [List.nil_append, show (at' + 1).toNat = at'.toNat + 1 by omega] at after_is
    subst after_is
    rw [map_fieldName] at hassumed
    simp only [pure_bind] at hassumed
    rw [bind_ok] at hassumed
    obtain ⟨small, hsmall, hassumed⟩ := hassumed
    cases small with
    | false => simp [pure_ok] at hassumed
    | true =>
    simp only [if_true] at hassumed
    rw [bind_ok] at hassumed
    obtain ⟨found, hfound, hassumed⟩ := hassumed
    try rw [pure_bind] at hassumed
    cases found with
    | true => simp [pure_ok] at hassumed
    | false =>
    simp only [Bool.not_false, if_true] at hassumed
    rw [bind_ok] at hassumed
    obtain ⟨read, hread, hassumed⟩ := hassumed
    rw [bind_ok] at hassumed
    obtain ⟨apart, hapart, hassumed⟩ := hassumed
    try rw [pure_bind] at hassumed
    cases apart with
    | false => simp [pure_ok] at hassumed
    | true =>
    simp only [if_true] at hassumed
    rw [bind_ok] at hassumed
    obtain ⟨before, hbefore, hassumed⟩ := hassumed
    have before_is := bindingsBefore_ok _ _ 0 (by omega) (by unfold Trellis.length at beyond; simp only [Int.ofNat_eq_natCast] at beyond; omega) _ _ hbefore
    simp only [List.nil_append, Int.toNat_zero, List.drop_zero] at before_is
    subst before_is
    have hearly : Trellis.all (m := M) (bindings.take at'.toNat) (fun one => do
        let e ← «copy».«fieldExpr» one
        let r ← «claims».«reads» e
        let h ← «claims».«has» r name 0
        pure (!h)) = some (.ok true) := by simpa only [bind_pure] using hassumed
    -- the step: either nothing changes, or the path is put where the name was
    rw [bind_ok] at hstep
    obtain ⟨b1, _, hstep⟩ := hstep
    cases b1 with
    | false =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | true =>
    simp only [if_true] at hstep
    rw [bind_ok] at hstep
    obtain ⟨next2, hn2, hstep⟩ := hstep
    have := add_ok _ _ _ hn2
    subst this
    rw [bind_ok] at hstep
    obtain ⟨b2, hsteady, hstep⟩ := hstep
    rw [pure_bind] at hstep
    cases b2 with
    | false =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | true =>
    simp only [if_true] at hstep
    rw [bind_ok] at hstep
    obtain ⟨b3, _, hstep⟩ := hstep
    rw [pure_bind] at hstep
    cases b3 with
    | false =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | true =>
    simp only [if_true] at hstep
    rw [bind_ok] at hstep
    obtain ⟨b4, _, hstep⟩ := hstep
    rw [pure_bind] at hstep
    cases b4 with
    | false =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | true =>
    simp only [if_true] at hstep
    rw [bind_ok] at hstep
    obtain ⟨others, hothers, hstep⟩ := hstep
    rw [bind_ok] at hstep
    obtain ⟨result', hput, hstep⟩ := hstep
    simp [pure_ok] at hstep
    subst hstep
    dsimp only at changed
    obtain ⟨tail, eq, mapped⟩ := withoutBinding_ok bindings at'.toNat name path 0 (by omega) [] others
      (by rw [show ((at'.toNat : Nat) : Int) = at' by omega]; exact hothers)
    rw [List.nil_append] at eq
    subst eq
    simp only [Int.toNat_zero, List.drop_zero, Nat.zero_le, if_true] at mapped
    unfold Trellis.map at mapped
    rw [List.mapM_append, bind_ok] at mapped
    obtain ⟨early', hearly', mapped⟩ := mapped
    rw [bind_ok] at mapped
    obtain ⟨late', hlate', mapped⟩ := mapped
    cases (pure_ok _ _).mp mapped
    clear mapped
    -- the earlier bindings do not read the name
    have unchanged : early' = bindings.take at'.toNat :=
      put_elsewhere name path _ (all_ok _ _ hearly) _ (by unfold Trellis.map; exact hearly')
    subst unchanged
    -- both run the earlier bindings the same way
    have split : bindings = bindings.take at'.toNat ++
        .«TFieldValue» name path :: bindings.drop (at'.toNat + 1) := by
      conv => lhs; rw [← List.take_append_drop at'.toNat bindings]
      rw [drop_of_get _ _ _ got]
    rw [show letIn meaning bindings result outer = letIn meaning (bindings.take at'.toNat ++
        .«TFieldValue» name path :: bindings.drop (at'.toNat + 1)) result outer by rw [← split],
      letIn_append, bind_ok] at original
    obtain ⟨env, henv, original⟩ := original
    rw [letIn_append, henv, ok_bind] at changed
    cases env with
    | none => simp [pure_ok] at original
    | some env =>
    dsimp only at original changed
    rw [letIn_cons, bind_ok] at original
    obtain ⟨u, hu, original⟩ := original
    cases u with
    | none => simp [pure_ok] at original
    | some u =>
    dsimp only [fn, fe] at original hu
    have fresh : ∀ f ∈ bindings.drop (at'.toNat + 1), fn f ≠ name ∧ fn f ∉ read := by
      intro f hf
      have named : fn f ∈ (bindings.drop (at'.toNat + 1)).map fn := List.mem_map_of_mem hf
      refine ⟨fun same => ?_, fun inside => ?_⟩
      · have absent := has_ok _ _ 0 (by omega) false hfound
        rw [same] at named
        simpa using absent.mpr (by simpa using named)
      · have no := lacks _ (fn f) (by simpa [map_ok, bind_ok, pure_ok] using all_ok _ _ hapart _ inside)
        exact no (by rw [← List.map_drop]; exact named)
    have smalls : Small ((bindings.drop (at'.toNat + 1)).map fe) := by
      have := steady_ok bindings (at' + 1) (by omega) hsteady
      rwa [show (at' + 1).toNat = at'.toNat + 1 by omega] at this
    obtain ⟨k, hk⟩ : ∃ k, «copy».«size» result = some (.ok (some k)) := by
      rw [«claims».«isSmall».eq_def] at hsmall
      try dsimp only at hsmall
      rw [bind_ok] at hsmall
      obtain ⟨o, ho, hsmall⟩ := hsmall
      cases o with
      | none => simp [pure_ok, bind_ok] at hsmall
      | some k => exact ⟨k, ho⟩
    have same := letIn_put meaning name path u read env hread hu _ late' result result' k smalls hk fresh
      (by unfold Trellis.map; exact hlate') hput (env ++ [⟨name, u⟩]) env
      ⟨by rw [look_snoc]; simp, fun other ho => by
          rw [look_snoc, ite_eq_right (by simpa using fun e : name = other => ho e.symm)],
        fun _ _ => rfl⟩ (some value) worked original changed
    exact same.symm
  all_goals exact Bool.noConfusion ((pure_ok _ _).mp hassumed)

theorem Proof.«claims».«replacingPathKeepsValue».holds : Claim.«claims».«replacingPathKeepsValue».holds := by
  intro meaning bindings result at' outer h
  rw [«claims».«replacingPathKeepsValue».eq_def] at h
  dsimp only at h
  by_cases below : at' < 0
  · simp [below, bind_ok, pure_ok] at h
  by_cases beyond : at' ≥ Trellis.length bindings
  · simp [below, beyond, bind_ok, pure_ok] at h
  have low : 0 ≤ at' := by omega
  simp only [below, beyond, decide_false, Bool.false_eq_true, ite_false, pure_bind] at h
  rw [bind_ok] at h
  obtain ⟨assumed, hassumed, h⟩ := h
  cases assumed with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  rw [bind_ok] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp [pure_ok] at h
  | some value =>
  dsimp only at h
  rw [bind_ok] at h
  obtain ⟨next, hstep, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨worked, hw, hsame⟩ := h
  have := path_step meaning bindings result at' outer low beyond hassumed value ho next hstep worked hw
  subst this
  exact same_self _ hsame

/-! The whole pass: one step after another. -/

theorem used_parts (bindings : List Field) (result : TE) (name : Text) (u : Bool)
    (h : «claims».«usedInFields» bindings result name = some (.ok u)) :
    ∃ r, «copy».«onlyRead» result name = some (.ok r) ∧
      ((r = false ∧ u = false) ∨ (r = true ∧ Trellis.all (m := M) bindings (fun one => do
        let e ← «copy».«fieldExpr» one
        «copy».«onlyRead» e name) = some (.ok u))) := by
  rw [«claims».«usedInFields».eq_def] at h
  dsimp only at h
  rw [bind_ok] at h
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, ?_⟩
  cases r
  · simp [pure_ok] at h
    exact .inl ⟨rfl, h⟩
  · exact .inr ⟨rfl, by simpa only [if_true, bind_pure] using h⟩

/-- A step at what is neither a record nor a field changes nothing that matters. -/
theorem step_keeps (m : Meaning) (bindings : List Field) (result : TE) (at' : Int) (outer : List Named)
    (low : 0 ≤ at') (more : ¬ at' ≥ Trellis.length bindings)
    (safe : «claims».«stepSafe» bindings result at' = some (.ok true)) (value : Value)
    (ho : «claims».«within» m bindings 0 result outer = some (.ok (some value)))
    (next : «record at bindings result» Int (List Field) TE)
    (hstep : «copy».«step» bindings result at' = some (.ok next)) (worked : Option Value)
    (hw : «claims».«within» m next.«bindings» 0 next.«result» outer = some (.ok worked)) :
    worked = some value := by
  have original := within_ok m bindings result 0 outer _ (by omega) ho
  have changed := within_ok m next.«bindings» next.«result» 0 outer _ (by omega) hw
  simp only [Int.toNat_zero, List.drop_zero] at original changed
  have kept : next.«bindings» = bindings → next.«result» = result → worked = some value := by
    intro a b
    rw [a, b, original] at changed
    cases changed; rfl
  have whole := hstep
  rw [«copy».«step».eq_def] at hstep
  dsimp only at hstep
  rw [bind_ok] at hstep
  obtain ⟨plus, _, hstep⟩ := hstep
  rw [pure_bind, bind_ok] at hstep
  obtain ⟨binding, hb, hstep⟩ := hstep
  rw [«claims».«stepSafe».eq_def] at safe
  dsimp only at safe
  rw [hb, ok_bind] at safe
  obtain ⟨name, ⟨line, kind, coercion, node⟩⟩ := binding
  dsimp only at safe hstep
  cases node
  all_goals dsimp only at safe hstep
  case TRecordValue spread vals layout =>
    cases coercion with
    | some c =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | none =>
    cases spread with
    | some base =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | none =>
    rw [bind_ok] at safe
    obtain ⟨u, hu, safe⟩ := safe
    cases u with
    | true =>
      exact takes_step m bindings result at' outer low more (by simpa [bind_pure] using safe)
        value ho next whole worked hw
    | false =>
      obtain ⟨r, hr, h⟩ := used_parts _ _ _ _ hu
      rw [hr, ok_bind] at hstep
      rcases h with ⟨rfl, _⟩ | ⟨rfl, hall⟩
      · simp [bind_ok, pure_ok] at hstep
        subst hstep
        exact kept rfl rfl
      · simp only [if_true, bind_pure] at hstep
        rw [hall, ok_bind] at hstep
        simp [bind_ok, pure_ok] at hstep
        subst hstep
        exact kept rfl rfl
  case TField target offset =>
    rw [bind_ok] at safe hstep
    obtain ⟨p, hp, safe⟩ := safe
    obtain ⟨p', hp', hstep⟩ := hstep
    rw [hp] at hp'
    cases hp'
    cases p with
    | false =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true] at safe hstep
    rw [bind_ok] at safe hstep
    obtain ⟨n1, hn1, safe⟩ := safe
    obtain ⟨n2, hn2, hstep⟩ := hstep
    rw [hn1] at hn2
    cases hn2
    rw [bind_ok] at safe hstep
    obtain ⟨st, hst, safe⟩ := safe
    obtain ⟨st', hst', hstep⟩ := hstep
    rw [hst] at hst'
    cases hst'
    rw [pure_bind] at safe hstep
    cases st with
    | false =>
      simp [bind_ok, pure_ok] at hstep
      subst hstep
      exact kept rfl rfl
    | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true] at safe hstep
    rw [bind_ok] at safe
    obtain ⟨u, hu, safe⟩ := safe
    cases u with
    | true =>
      exact path_step m bindings result at' outer low more (by simpa [bind_pure] using safe)
        value ho next whole worked hw
    | false =>
      obtain ⟨r, hr, h⟩ := used_parts _ _ _ _ hu
      rw [hr, ok_bind] at hstep
      rcases h with ⟨rfl, _⟩ | ⟨rfl, hall⟩
      · simp [bind_ok, pure_ok] at hstep
        subst hstep
        exact kept rfl rfl
      · simp only [if_true, pure_bind] at hstep
        rw [hall, ok_bind] at hstep
        simp [bind_ok, pure_ok] at hstep
        subst hstep
        exact kept rfl rfl
  all_goals
    simp [bind_ok, pure_ok] at hstep
    subst hstep
    exact kept rfl rfl

theorem step_low (bindings : List Field) (result : TE) (at' : Int)
    (next : «record at bindings result» Int (List Field) TE)
    (h : «copy».«step» bindings result at' = some (.ok next)) : 0 ≤ at' := by
  rw [«copy».«step».eq_def] at h
  dsimp only at h
  rw [bind_ok] at h
  obtain ⟨plus, _, h⟩ := h
  rw [pure_bind, bind_ok] at h
  obtain ⟨binding, hb, _⟩ := h
  exact (index_ok _ _ _ hb).1

/-- The pass, from any binding on. -/
theorem pass (m : Meaning) (outer : List Named) (value : Value) (bindings : List Field) (result : TE)
    (at' : Int) (node : «typed».«TNode») (h : «copy».«unbuilt» bindings result at' = some (.ok node))
    (safe : «claims».«stagesWork» m bindings result at' outer = some (.ok true))
    (ho : «claims».«within» m bindings 0 result outer = some (.ok (some value))) :
    ∃ bs r, node = .«TLetIn» bs r ∧ letIn m bs r outer = some (.ok (some value)) := by
  revert bindings result at' node
  have all : ∀ (bindings : List Field) (result : TE) (at' : Int) (node : «typed».«TNode»),
      «copy».«unbuilt» bindings result at' = some (.ok node) →
      «claims».«stagesWork» m bindings result at' outer = some (.ok true) →
      «claims».«within» m bindings 0 result outer = some (.ok (some value)) →
      ∃ bs r, node = .«TLetIn» bs r ∧ letIn m bs r outer = some (.ok (some value)) := by
    refine «copy».«unbuilt».fixpoint_induct (motive := fun f => ∀ bindings result at' node,
      f bindings result at' = some (.ok node) →
      «claims».«stagesWork» m bindings result at' outer = some (.ok true) →
      «claims».«within» m bindings 0 result outer = some (.ok (some value)) →
      ∃ bs r, node = .«TLetIn» bs r ∧ letIn m bs r outer = some (.ok (some value))) ?_ ?_
    · refine Lean.Order.admissible_pi_apply (fun bindings (g : TE → Int → M «typed».«TNode») => ∀ result at' node,
        g result at' = some (.ok node) →
        «claims».«stagesWork» m bindings result at' outer = some (.ok true) →
        «claims».«within» m bindings 0 result outer = some (.ok (some value)) →
        ∃ bs r, node = .«TLetIn» bs r ∧ letIn m bs r outer = some (.ok (some value))) (fun bindings => ?_)
      refine Lean.Order.admissible_pi_apply (fun result (g : Int → M «typed».«TNode») => ∀ at' node,
        g at' = some (.ok node) →
        «claims».«stagesWork» m bindings result at' outer = some (.ok true) →
        «claims».«within» m bindings 0 result outer = some (.ok (some value)) →
        ∃ bs r, node = .«TLetIn» bs r ∧ letIn m bs r outer = some (.ok (some value))) (fun result => ?_)
      refine Lean.Order.admissible_pi_apply (fun at' (x : M «typed».«TNode») => ∀ node,
        x = some (.ok node) →
        «claims».«stagesWork» m bindings result at' outer = some (.ok true) →
        «claims».«within» m bindings 0 result outer = some (.ok (some value)) →
        ∃ bs r, node = .«TLetIn» bs r ∧ letIn m bs r outer = some (.ok (some value))) (fun at' => ?_)
      refine Lean.Order.admissible_pi _ (fun node => ?_)
      exact Lean.Order.Option.admissible_eq_some _ _
    · intro f ih bindings result at' node h safe ho
      by_cases done : at' ≥ Trellis.length bindings
      · simp [done, pure_ok] at h
        refine ⟨bindings, result, h.symm, ?_⟩
        have := within_ok m bindings result 0 outer _ (by omega) ho
        simpa using this
      simp only [done, decide_false, Bool.false_eq_true, if_false] at h
      rw [bind_ok] at h
      obtain ⟨next, hstep, h⟩ := h
      rw [pure_bind] at h
      rw [«claims».«stagesWork».eq_def] at safe
      simp only [done, decide_false, Bool.false_eq_true, if_false] at safe
      try rw [pure_bind] at safe
      rw [bind_ok] at safe
      obtain ⟨here, hhere, safe⟩ := safe
      cases here with
      | false => simp [pure_ok] at safe
      | true =>
      simp only [Bool.not_true, Bool.false_eq_true, if_false] at safe
      try rw [pure_bind] at safe
      rw [bind_ok] at safe
      obtain ⟨next', hnext, safe⟩ := safe
      rw [hstep] at hnext
      cases hnext
      try rw [pure_bind] at safe
      rw [bind_ok] at safe
      obtain ⟨w, hw, safe⟩ := safe
      cases w with
      | none => simp [pure_ok] at safe
      | some w =>
      have same := step_keeps m bindings result at' outer (step_low _ _ _ _ hstep) done hhere value ho next hstep _ hw
      cases same
      exact ih next.«bindings» next.«result» next.«at» node h (by simpa [bind_pure] using safe) hw
  intro bindings result at' node h safe ho
  exact all bindings result at' node h safe ho

theorem Proof.«claims».«unbuildingKeepsValue».holds : Claim.«claims».«unbuildingKeepsValue».holds := by
  intro meaning bindings result at' outer h
  rw [«claims».«unbuildingKeepsValue».eq_def] at h
  try dsimp only at h
  by_cases below : at' < 0
  · simp [below, bind_ok, pure_ok] at h
  have low : 0 ≤ at' := by omega
  simp only [below, decide_false, Bool.false_eq_true, ite_false] at h
  try rw [pure_bind] at h
  rw [bind_ok] at h
  obtain ⟨works, hworks, h⟩ := h
  cases works with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  try rw [pure_bind] at h
  rw [bind_ok] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp [pure_ok] at h
  | some value =>
  dsimp only at h
  try simp only [bind_pure] at h
  rw [bind_ok] at h
  obtain ⟨built, hbuilt, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨around, haround, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨worked, hw, hsame⟩ := h
  obtain ⟨bs, r, rfl, gives⟩ := pass meaning outer value bindings result at' built hbuilt hworks ho
  obtain ⟨line, kind, coercion, node⟩ := result
  rw [«claims».«around».eq_def] at haround
  simp [pure_ok] at haround
  subst haround
  rw [«claims».«valueOf».eq_def] at hw
  dsimp only at hw
  have inside := within_ok meaning bs r 0 outer worked (by omega) (by simpa only [bind_pure] using hw)
  simp only [Int.toNat_zero, List.drop_zero] at inside
  rw [gives] at inside
  cases inside
  exact same_self _ hsame
