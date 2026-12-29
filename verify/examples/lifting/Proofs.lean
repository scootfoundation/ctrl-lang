import Model
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Trellis

abbrev TE := «typed».«TExpr»
abbrev FV := «typed».«TFieldValue»
abbrev Named := «record name value» Text Text
abbrev Meaning := «record apply call» (Text → List Text → M (Option Text))
  (Text → List Text → List Named → M (Option («record assigned value» (List Named) Text)))
abbrev St := «record env value» (List Named) Text
abbrev Sts := «record env values» (List Named) (List Text)
abbrev Done := «record args first quiet» (List TE) (List FV) Bool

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

theorem lifted_ok {σ ε α : Type} {x : M α} {a : α} {s t : σ}
    (h : (liftM x : E σ ε α) s = some (.ok a, t)) : x = some (.ok a) := by
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r => cases r <;> cases h <;> rfl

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

theorem lift_state {σ ε α : Type} {x : M α} {a : α} {s t : σ}
    (h : (liftM x : E σ ε α) s = some (.ok a, t)) : t = s := by
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r => cases r <;> cases h <;> rfl

theorem length_is {α : Type} (l : List α) : Trellis.length l = (l.length : Int) := rfl

/-! Names of copies, and names of the source. -/

def isCopy : Text → Bool
  | c :: _ => c == 35
  | [] => false

def src (env : List Named) : List Named := env.filter (fun b => !isCopy b.«name»)

def look (env : List Named) (wanted : Text) : Option Text :=
  (env.reverse.find? (fun b => b.«name» == wanted)).map (·.«value»)

def names (env : List Named) : List Text := env.map (·.«name»)

theorem hash_is : text "#" = [35] := by decide +kernel

theorem starts_hash (x : Text) : «standard/string».«startsWith» x (text "#") = some (.ok (isCopy x)) := by
  rw [hash_is]
  unfold «standard/string».«startsWith»
  cases x with
  | nil =>
    have short : ¬ Trellis.length ([35] : Text) ≤ Trellis.length ([] : Text) := by decide
    simp only [short, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure]
    rfl
  | cons c rest =>
    have long : Trellis.length ([35] : Text) ≤ Trellis.length (c :: rest) := by
      simp only [length_is, List.length_cons, List.length_nil]; omega
    have zero : Trellis.add 0 0 = some (.ok 0) := by rfl
    have one : Trellis.add 0 1 = some (.ok 1) := by rfl
    have first : Trellis.byteAt (c :: rest) 0 = some (.ok (Int.ofNat c.toNat)) := by rfl
    have second : Trellis.byteAt ([35] : Text) 0 = some (.ok 35) := by rfl
    have more : «standard/string».«matchesAt» (c :: rest) [35] 0 1 = pure true := by
      rw [«standard/string».«matchesAt»]
      have yes : ((1 : Int) == Trellis.length ([35] : Text)) = true := by decide
      simp [yes]
    have no : ¬ ((0 : Int) == Trellis.length ([35] : Text)) = true := by decide
    have matched : «standard/string».«matchesAt» (c :: rest) [35] 0 0 = some (.ok (c == 35)) := by
      rw [«standard/string».«matchesAt»]
      simp only [no, ite_false, pure_bind, zero, one, ok_bind, first, second, more]
      by_cases same : c = 35
      · subst same; rfl
      · have differ : (Int.ofNat c.toNat != 35) = true := by
          simp only [bne_iff_ne, ne_eq, Int.ofNat_eq_natCast]
          intro h
          apply same
          apply UInt8.toNat_inj.mp
          have : c.toNat = 35 := by omega
          simpa using this
        have : (c == 35) = false := by simpa using same
        simp only [differ, ite_true, this]
        rfl
    simp only [long, decide_true, ite_true, pure_bind, bind_pure, matched]
    rfl

theorem look_append (p q : List Named) (x : Text) : look (p ++ q) x = (look q x).or (look p x) := by
  unfold look
  rw [List.reverse_append, List.find?_append]
  cases q.reverse.find? (fun b => b.«name» == x) <;> simp

theorem look_none (q : List Named) (x : Text) (absent : x ∉ names q) : look q x = none := by
  unfold look
  have : q.reverse.find? (fun b => b.«name» == x) = none := by
    rw [List.find?_eq_none]
    intro b mem same
    have same : b.«name» = x := by simpa using same
    exact absent (List.mem_map.mpr ⟨b, List.mem_reverse.mp mem, same⟩)
  rw [this]; rfl

theorem look_mem (q : List Named) (x v : Text) (h : look q x = some v) : x ∈ names q := by
  by_cases mem : x ∈ names q
  · exact mem
  · rw [look_none q x mem] at h; cases h

theorem src_append (p q : List Named) : src (p ++ q) = src p ++ src q := List.filter_append ..

theorem src_copies (q : List Named) (all : ∀ b ∈ q, isCopy b.«name» = true) : src q = [] := by
  unfold src
  rw [List.filter_eq_nil_iff]
  intro b mem
  simp [all b mem]

theorem src_source (q : List Named) (all : ∀ b ∈ q, isCopy b.«name» = false) : src q = q := by
  unfold src
  rw [List.filter_eq_self]
  intro b mem
  simp [all b mem]

/-- `two` reads as `one` does. -/
def Agree (one two : List Named) : Prop :=
  (∀ x v, look one x = some v → look two x = some v) ∧ src one = src two

theorem agree_refl (e : List Named) : Agree e e := ⟨fun _ _ h => h, rfl⟩

theorem agree_trans {a b c : List Named} (one : Agree a b) (two : Agree b c) : Agree a c :=
  ⟨fun x v h => two.1 x v (one.1 x v h), one.2.trans two.2⟩

theorem agree_append {a b : List Named} (same : Agree a b) (q : List Named) : Agree (a ++ q) (b ++ q) := by
  refine ⟨fun x v h => ?_, by rw [src_append, src_append, same.2]⟩
  rw [look_append] at h ⊢
  cases e : look q x with
  | some w => rw [e] at h; exact h
  | none => rw [e] at h; simpa using same.1 x v (by simpa using h)

/-- Bindings of copies, of names not yet there, change no reading. -/
theorem agree_more (e q : List Named) (copies : ∀ b ∈ q, isCopy b.«name» = true)
    (fresh : ∀ x ∈ names q, x ∉ names e) : Agree e (e ++ q) := by
  refine ⟨fun x v h => ?_, by rw [src_append, src_copies q copies, List.append_nil]⟩
  have : x ∉ names q := fun mem => fresh x mem (look_mem e x v h)
  rw [look_append, look_none q x this]
  exact h

theorem lookUp_ok (env : List Named) (wanted : Text) (at' : Int) (r : Option Text)
    (high : at' < Trellis.length env)
    (h : «claims».«lookUp» env wanted at' = some (.ok r)) : r = look (env.take (at' + 1).toNat) wanted := by
  induction size : (at' + 1).toNat generalizing at' with
  | zero =>
    have low : at' < 0 := by omega
    rw [«claims».«lookUp»] at h
    simp only [low, decide_true, ite_true, pure_bind, pure_ok] at h
    subst h; simp [look]
  | succ k ih =>
    have low : ¬ at' < 0 := by omega
    have high' : ¬ at' ≥ Trellis.length env := by omega
    rw [«claims».«lookUp»] at h
    simp only [low, high', decide_false, Bool.false_eq_true, ite_false, pure_bind] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨_, got⟩ := index_ok _ _ _ hhere
    have place : at'.toNat = k := by omega
    rw [place] at got
    obtain ⟨small, same⟩ := List.getElem?_eq_some_iff.mp got
    have snoc : env.take (k + 1) = env.take k ++ [here] := by
      rw [← same, List.take_succ_eq_append_getElem small]
    rw [snoc]
    unfold look
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.find?_cons]
    cases e : here.«name» == wanted
    · simp only [e, Bool.false_eq_true, ite_false] at h
      obtain ⟨before, hbefore, h⟩ := (bind_ok _ _ _).mp h
      have step : before = at' - 1 := by
        unfold Trellis.sub at hbefore
        exact ((checked_eq_ok _ _).mp hbefore).2.symm
      subst step
      have := ih (at' - 1) (by omega) h (by omega)
      simpa [look] using this
    · simp only [e, ite_true] at h
      obtain ⟨again, hagain, h⟩ := (bind_ok _ _ _).mp h
      rw [hhere] at hagain
      cases hagain
      rw [pure_ok] at h
      subst h; rfl

theorem source_ok (env : List Named) (at' : Int) (done r : List Named) (low : 0 ≤ at')
    (h : «claims».«source» env at' done = some (.ok r)) : r = done ++ src (env.drop at'.toNat) := by
  induction size : env.length - at'.toNat generalizing at' done with
  | zero =>
    have high : at' ≥ Trellis.length env := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«source»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]
    simp [src]
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length env := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«source»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    have got := (index_ok _ _ _ hhere).2
    rw [starts_hash, ok_bind] at h
    have next : (at' + 1).toNat = at'.toNat + 1 := by omega
    rw [drop_of_get _ _ _ got]
    cases e : isCopy here.«name»
    · simp only [e, Bool.false_eq_true, ite_false] at h
      obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
      obtain ⟨again, hagain, h⟩ := (bind_ok _ _ _).mp h
      rw [hhere] at hagain
      cases hagain
      cases add_ok _ _ _ hsum
      have := ih (at' + 1) _ (by omega) h (by omega)
      rw [next] at this
      rw [this]
      simp [src, List.filter_cons, e]
    · simp only [e, ite_true] at h
      obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
      cases add_ok _ _ _ hsum
      have := ih (at' + 1) _ (by omega) h (by omega)
      rw [next] at this
      rw [this]
      simp [src, List.filter_cons, e]

/-! The names an expression binds. -/

mutual
def bnd : TE → List Text
  | .«TExpr» _ _ _ node => bndN node
def bndN : «typed».«TNode» → List Text
  | .«TBuiltin» _ args _ => bndL args
  | .«TDirect» _ _ args _ _ => bndL args
  | .«TNegate» operand => bnd operand
  | .«TBinary» _ left right _ => bnd left ++ bnd right
  | .«TLetIn» bindings result => bndB bindings ++ bnd result
  | _ => []
def bndL : List TE → List Text
  | [] => []
  | a :: rest => bnd a ++ bndL rest
def bndB : List FV → List Text
  | [] => []
  | b :: rest => bndF b ++ bndB rest
def bndF : FV → List Text
  | .«TFieldValue» name value => bnd value ++ [name]
end

theorem bnd_mem_L (args : List TE) (a : TE) (mem : a ∈ args) : ∀ x ∈ bnd a, x ∈ bndL args := by
  induction args with
  | nil => cases mem
  | cons b rest ih =>
    intro x hx
    rw [bndL, List.mem_append]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Or.inl hx
    · exact Or.inr (ih mem x hx)

theorem bnd_mem_B (bs : List FV) (name : Text) (value : TE) (mem : (.«TFieldValue» name value : FV) ∈ bs) :
    (∀ x ∈ bnd value, x ∈ bndB bs) ∧ name ∈ bndB bs := by
  induction bs with
  | nil => cases mem
  | cons b rest ih =>
    rw [bndB]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨fun x hx => by simp [bndF, hx], by simp [bndF]⟩
    · exact ⟨fun x hx => List.mem_append_right _ ((ih mem).1 x hx), List.mem_append_right _ (ih mem).2⟩

/-! What working out gives, over lists. -/

def vals (m : Meaning) : List TE → List Named → List Text → M (Option Sts)
  | [], env, done => pure (some ⟨env, done⟩)
  | a :: rest, env, done => «claims».«valueOf» m a env >>= fun
    | some found => vals m rest found.«env» (done ++ [found.«value»])
    | none => pure none

def bnds (m : Meaning) : List FV → List Named → M (Option (List Named))
  | [], env => pure (some env)
  | .«TFieldValue» name value :: rest, env => «claims».«valueOf» m value env >>= fun
    | some found => bnds m rest (found.«env» ++ [⟨name, found.«value»⟩])
    | none => pure none

theorem valuesOf_vals (m : Meaning) (es : List TE) (env : List Named) (at' : Int) (done : List Text)
    (r : Option Sts) (low : 0 ≤ at') (h : «claims».«valuesOf» m es env at' done = some (.ok r)) :
    vals m (es.drop at'.toNat) env done = some (.ok r) := by
  induction size : es.length - at'.toNat generalizing at' env done with
  | zero =>
    have high : at' ≥ Trellis.length es := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«valuesOf»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length es := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«valuesOf»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    have got := (index_ok _ _ _ hhere).2
    rw [drop_of_get _ _ _ got, vals, bind_ok]
    obtain ⟨found, hfound, h⟩ := (bind_ok _ _ _).mp h
    refine ⟨found, hfound, ?_⟩
    cases found with
    | none => simpa using h
    | some found =>
      simp only at h ⊢
      obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
      cases add_ok _ _ _ hsum
      have next : (at' + 1).toNat = at'.toNat + 1 := by omega
      have := ih _ (at' + 1) _ (by omega) h (by omega)
      rwa [next] at this

theorem bind_bnds (m : Meaning) (bs : List FV) (env : List Named) (at' : Int)
    (r : Option (List Named)) (low : 0 ≤ at') (h : «claims».«bind» m bs env at' = some (.ok r)) :
    bnds m (bs.drop at'.toNat) env = some (.ok r) := by
  induction size : bs.length - at'.toNat generalizing at' env with
  | zero =>
    have high : at' ≥ Trellis.length bs := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«bind»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length bs := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«bind»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    have got := (index_ok _ _ _ hhere).2
    rw [drop_of_get _ _ _ got]
    obtain ⟨name, value⟩ := here
    rw [bnds, bind_ok]
    obtain ⟨found, hfound, h⟩ := (bind_ok _ _ _).mp h
    refine ⟨found, hfound, ?_⟩
    cases found with
    | none => simpa using h
    | some found =>
      simp only at h ⊢
      obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
      cases add_ok _ _ _ hsum
      have next : (at' + 1).toNat = at'.toNat + 1 := by omega
      have := ih _ (at' + 1) (by omega) h (by omega)
      rwa [next] at this

theorem vals_append (m : Meaning) (p q : List TE) (env : List Named) (done : List Text) (r : Option Sts)
    (h : vals m (p ++ q) env done = some (.ok r)) :
    ∃ o, vals m p env done = some (.ok o) ∧
      (match o with | some s => vals m q s.«env» s.«values» = some (.ok r) | none => r = none) := by
  induction p generalizing env done with
  | nil => exact ⟨some ⟨env, done⟩, rfl, h⟩
  | cons a rest ih =>
    rw [List.cons_append, vals] at h
    obtain ⟨found, hfound, h⟩ := (bind_ok _ _ _).mp h
    cases found with
    | none =>
      refine ⟨none, ?_, ?_⟩
      · rw [vals, hfound, ok_bind]; rfl
      · rw [pure_ok] at h; exact h.symm
    | some found =>
      obtain ⟨o, ho, after⟩ := ih _ _ h
      exact ⟨o, by rw [vals, hfound, ok_bind]; exact ho, after⟩

theorem bnds_append (m : Meaning) (p q : List FV) (env : List Named) (r : Option (List Named))
    (h : bnds m (p ++ q) env = some (.ok r)) :
    ∃ o, bnds m p env = some (.ok o) ∧
      (match o with | some e => bnds m q e = some (.ok r) | none => r = none) := by
  induction p generalizing env with
  | nil => exact ⟨some env, rfl, h⟩
  | cons a rest ih =>
    obtain ⟨name, value⟩ := a
    rw [List.cons_append, bnds] at h
    obtain ⟨found, hfound, h⟩ := (bind_ok _ _ _).mp h
    cases found with
    | none =>
      refine ⟨none, ?_, ?_⟩
      · rw [bnds, hfound, ok_bind]; rfl
      · rw [pure_ok] at h; exact h.symm
    | some found =>
      obtain ⟨o, ho, after⟩ := ih _ h
      exact ⟨o, by rw [bnds, hfound, ok_bind]; exact ho, after⟩

/-! Which expressions assign nothing. -/

def Calm (e : TE) : Prop :=
  «inline».«isCalm» e = some (.ok true) ∨ ∃ k, «copy».«size» e = some (.ok (some k))

theorem sizes_ok (items : List TE) (total : Option Int) (k : Int)
    (h : Trellis.fold (m := M) items total (fun total_ item_ => do
      pure (← (match total_ with
        | some count_ => do
          pure (← (match (← «copy».«size» item_) with
            | some more_ => do pure (some (← Trellis.add count_ more_))
            | none => do pure none))
        | none => do pure none))) = some (.ok (some k))) :
    (∃ c, total = some c) ∧ ∀ a ∈ items, ∃ j, «copy».«size» a = some (.ok (some j)) := by
  unfold Trellis.fold at h
  induction items generalizing total with
  | nil =>
    rw [List.foldlM_nil, pure_ok] at h
    exact ⟨⟨k, h⟩, by simp⟩
  | cons a rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨next, hnext, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨⟨c, is⟩, others⟩ := ih next h
    subst is
    cases total with
    | none => simp [pure_ok] at hnext
    | some count =>
      try simp only [bind_pure, pure_bind] at hnext
      obtain ⟨found, hfound, hnext⟩ := (bind_ok _ _ _).mp hnext
      cases found with
      | none => simp [pure_ok] at hnext
      | some j =>
        refine ⟨⟨count, rfl⟩, fun b mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨j, hfound⟩
        · exact others b mem

theorem size_under (items : List TE) (k : Int) (h : «copy».«sizes» items = some (.ok (some k))) :
    ∀ a ∈ items, ∃ j, «copy».«size» a = some (.ok (some j)) := by
  rw [«copy».«sizes»] at h
  try simp only [bind_pure] at h
  exact (sizes_ok items (some 1) k h).2

theorem calm_negate (line kind) (x : TE)
    (h : Calm (.«TExpr» line kind none (.«TNegate» x))) : Calm x := by
  rcases h with h | ⟨k, h⟩
  · rw [«inline».«isCalm».eq_def] at h
    dsimp only at h
    try simp only [bind_pure, pure_bind] at h
    obtain ⟨found, hfound, h⟩ := (bind_ok _ _ _).mp h
    cases found with
    | none => simp [pure_ok] at h
    | some k =>
      rw [«copy».«size».eq_def] at hfound
      dsimp only at hfound
      try try simp only [bind_pure, pure_bind] at hfound
      exact Or.inr (size_under _ _ hfound x (by simp))
  · rw [«copy».«size».eq_def] at h
    dsimp only at h
    try simp only [bind_pure, pure_bind] at h
    exact Or.inr (size_under _ _ h x (by simp))

theorem calm_binary (line kind op about) (l r : TE)
    (h : Calm (.«TExpr» line kind none (.«TBinary» op l r about))) : Calm l ∧ Calm r := by
  have size : ∃ k, «copy».«size» (.«TExpr» line kind none (.«TBinary» op l r about)) = some (.ok (some k)) := by
    rcases h with h | h
    · rw [«inline».«isCalm».eq_def] at h
      dsimp only at h
      try simp only [bind_pure, pure_bind] at h
      obtain ⟨found, hfound, h⟩ := (bind_ok _ _ _).mp h
      cases found with
      | none => simp [pure_ok] at h
      | some k => exact ⟨k, hfound⟩
    · exact h
  obtain ⟨k, h⟩ := size
  rw [«copy».«size».eq_def] at h
  dsimp only at h
  try simp only [bind_pure, pure_bind] at h
  exact ⟨Or.inr (size_under _ _ h l (by simp)), Or.inr (size_under _ _ h r (by simp))⟩

theorem kinds (name : Text) : «claims».«isNumberKind» name = «inline».«isNumberKind» name := rfl

theorem kind_pure (name : Text) : ∃ b, «inline».«isNumberKind» name = some (.ok b) := by
  refine ⟨name == text "toSingle" || name == text "fromSingle" || name == text "toNumber", ?_⟩
  unfold «inline».«isNumberKind»
  cases name == text "toSingle" <;> cases name == text "fromSingle" <;> rfl

theorem calm_builtin (line kind name about) (args : List TE)
    (h : Calm (.«TExpr» line kind none (.«TBuiltin» name args about))) :
    «inline».«isNumberKind» name = some (.ok true) ∧ ∀ a ∈ args, Calm a := by
  rcases h with h | ⟨k, h⟩
  · rw [«inline».«isCalm».eq_def] at h
    dsimp only at h
    try simp only [bind_pure, pure_bind] at h
    obtain ⟨number, hnumber, h⟩ := (bind_ok _ _ _).mp h
    cases number with
    | false => simp [pure_ok] at h
    | true =>
      simp only [ite_true] at h
      exact ⟨hnumber, fun a mem => Or.inl (all_ok _ _ (by simpa using h) a mem)⟩
  · have no : «copy».«size» (.«TExpr» line kind none (.«TBuiltin» name args about)) = some (.ok none) := by
      rw [«copy».«size».eq_def]; rfl
    rw [no] at h
    cases h

theorem calm_direct (line kind id types args passed effects)
    (h : Calm (.«TExpr» line kind none (.«TDirect» id types args passed effects))) : False := by
  have no : «copy».«size» (.«TExpr» line kind none (.«TDirect» id types args passed effects)) = some (.ok none) := by
    rw [«copy».«size».eq_def]; rfl
  rcases h with h | ⟨k, h⟩
  · rw [«inline».«isCalm».eq_def] at h
    dsimp only at h
    try simp only [bind_pure, pure_bind] at h
    rw [no, ok_bind] at h
    simp [pure_ok] at h
  · rw [no] at h
    cases h

theorem calm_let (line kind) (bs : List FV) (result : TE)
    (h : Calm (.«TExpr» line kind none (.«TLetIn» bs result))) :
    (∀ name value, (.«TFieldValue» name value : FV) ∈ bs → Calm value) ∧ Calm result := by
  rcases h with h | ⟨k, h⟩
  · rw [«inline».«isCalm».eq_def] at h
    dsimp only at h
    try simp only [bind_pure, pure_bind] at h
    obtain ⟨all', hall, h⟩ := (bind_ok _ _ _).mp h
    cases all' with
    | false => simp [pure_ok] at h
    | true =>
      simp only [ite_true] at h
      refine ⟨fun name value mem => ?_, Or.inl (by simpa using h)⟩
      have := all_ok _ _ hall _ mem
      rw [«inline».«isCalmBinding»] at this
      exact Or.inl (by simpa using this)
  · rw [«copy».«size».eq_def] at h
    dsimp only at h
    simp [pure_ok] at h

/-! What working out an expression does to the names. -/

theorem claim_pure (found : Option Text) (env : List Named) :
    «claims».«pure» found env = pure (found.map (fun v => (⟨env, v⟩ : St))) := by
  cases found <;> simp [«claims».«pure»]

theorem all_source (list : List Named) :
    Trellis.all (m := M) list (fun one_ => do
      pure (!(← «standard/string».«startsWith» one_.«name» (text "#")))) =
      pure (list.all (fun b => !isCopy b.«name»)) := by
  unfold Trellis.all
  induction list with
  | nil => rfl
  | cons a rest ih =>
    have one : (do pure (!(← «standard/string».«startsWith» a.«name» (text "#"))) : M Bool)
        = pure (!isCopy a.«name») := by
      rw [starts_hash]; rfl
    rw [List.allM, one, pure_bind, List.all_cons]
    cases isCopy a.«name»
    · simpa using ih
    · rfl

theorem called_ok (outcome : Option («record assigned value» (List Named) Text)) (env : List Named)
    (r : Option St) (h : «claims».«called» outcome env = some (.ok r)) :
    r = match outcome with
      | some f => if f.«assigned».all (fun b => !isCopy b.«name») then some ⟨env ++ f.«assigned», f.«value»⟩ else none
      | none => none := by
  unfold «claims».«called» at h
  cases outcome with
  | none => simp only [pure_bind, bind_pure, pure_ok] at h; exact h.symm
  | some f =>
    simp only [all_source, pure_bind, bind_pure] at h ⊢
    split at h <;> rename_i c <;> simp only [c, pure_ok, ite_true, Bool.false_eq_true, ite_false] at h ⊢ <;> exact h.symm

def Under (m : Meaning) (e : TE) : Prop :=
  ∀ (env env2 env' : List Named) (v : Text) (r2 : Option St), Agree env env2 →
    «claims».«valueOf» m e env = some (.ok (some ⟨env', v⟩)) → «claims».«valueOf» m e env2 = some (.ok r2) →
    ∃ more, env' = env ++ more ∧ (∀ b ∈ more, isCopy b.«name» = false) ∧ (Calm e → more = [])
      ∧ r2 = some ⟨env2 ++ more, v⟩

theorem under_vals (m : Meaning) (es : List TE) (each : ∀ e ∈ es, Under m e)
    (env env2 env' : List Named) (done vs : List Text) (r2 : Option Sts) (same : Agree env env2)
    (one : vals m es env done = some (.ok (some ⟨env', vs⟩))) (two : vals m es env2 done = some (.ok r2)) :
    ∃ more, env' = env ++ more ∧ (∀ b ∈ more, isCopy b.«name» = false) ∧ ((∀ a ∈ es, Calm a) → more = [])
      ∧ r2 = some ⟨env2 ++ more, vs⟩ := by
  induction es generalizing env env2 done with
  | nil =>
    simp only [vals, pure_ok, Option.some.injEq] at one two
    cases one
    exact ⟨[], by simp, by simp, fun _ => rfl, by simp [← two]⟩
  | cons a rest ih =>
    rw [vals] at one two
    obtain ⟨f1, h1, one⟩ := (bind_ok _ _ _).mp one
    obtain ⟨f2, h2, two⟩ := (bind_ok _ _ _).mp two
    cases f1 with
    | none => simp [pure_ok] at one
    | some f1 =>
      obtain ⟨e1, v1⟩ := f1
      obtain ⟨d1, is1, src1, calm1, is2⟩ := each a (by simp) env env2 e1 v1 f2 same h1 h2
      subst is1 is2
      dsimp only at one two
      obtain ⟨d2, is3, src2, calm2, is4⟩ := ih (fun e mem => each e (List.mem_cons_of_mem _ mem))
        _ _ _ (agree_append same d1) one two
      refine ⟨d1 ++ d2, by rw [is3, List.append_assoc], ?_, fun calm => ?_, by rw [is4, List.append_assoc]⟩
      · intro b mem
        rcases List.mem_append.mp mem with mem | mem
        · exact src1 b mem
        · exact src2 b mem
      · rw [calm1 (calm a (by simp)), calm2 (fun e mem => calm e (List.mem_cons_of_mem _ mem))]
        rfl

theorem under_bnds (m : Meaning) (bs : List FV)
    (each : ∀ name value, (.«TFieldValue» name value : FV) ∈ bs → Under m value)
    (env env2 env' : List Named) (r2 : Option (List Named)) (same : Agree env env2)
    (one : bnds m bs env = some (.ok (some env'))) (two : bnds m bs env2 = some (.ok r2)) :
    ∃ more, env' = env ++ more ∧ r2 = some (env2 ++ more)
      ∧ ((∀ name value, (.«TFieldValue» name value : FV) ∈ bs → Calm value) →
          (∀ name value, (.«TFieldValue» name value : FV) ∈ bs → isCopy name = true) → src more = []) := by
  induction bs generalizing env env2 with
  | nil =>
    simp only [bnds, pure_ok, Option.some.injEq] at one two
    subst one
    exact ⟨[], by simp, by simp [← two], fun _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨name, value⟩ := a
    rw [bnds] at one two
    obtain ⟨f1, h1, one⟩ := (bind_ok _ _ _).mp one
    obtain ⟨f2, h2, two⟩ := (bind_ok _ _ _).mp two
    cases f1 with
    | none => simp [pure_ok] at one
    | some f1 =>
      obtain ⟨e1, v1⟩ := f1
      obtain ⟨d1, is1, src1, calm1, is2⟩ := each name value (by simp) env env2 e1 v1 f2 same h1 h2
      subst is1 is2
      dsimp only at one two
      have next : Agree (env ++ d1 ++ [⟨name, v1⟩]) (env2 ++ d1 ++ [⟨name, v1⟩]) :=
        agree_append (agree_append same d1) _
      obtain ⟨d2, is3, is4, calm2⟩ := ih (fun n v mem => each n v (List.mem_cons_of_mem _ mem))
        _ _ next one two
      refine ⟨d1 ++ [⟨name, v1⟩] ++ d2, by rw [is3]; simp, by rw [is4]; simp, fun calm copies => ?_⟩
      have first := calm1 (calm name value (by simp))
      have mine := copies name value (by simp)
      rw [first, src_append, calm2 (fun n v mem => calm n v (List.mem_cons_of_mem _ mem))
        (fun n v mem => copies n v (List.mem_cons_of_mem _ mem))]
      simp [src, mine]

theorem under_step (m : Meaning) (e : TE)
    (smaller : ∀ y : TE, sizeOf y < sizeOf e → (∀ x ∈ bnd y, isCopy x = true) → Under m y)
    (good : ∀ x ∈ bnd e, isCopy x = true) : Under m e := by
  obtain ⟨line, kind, coercion, node⟩ := e
  intro env env2 env' v r2 same one two
  cases coercion with
  | some c =>
    rw [«claims».«valueOf».eq_def] at one
    simp [pure_ok] at one
  | none =>
  rw [«claims».«valueOf».eq_def] at one two
  dsimp only at one two
  cases node with
  | TInt t =>
    simp only [claim_pure, pure_bind, bind_pure] at one two
    obtain ⟨o, ho, one⟩ := (bind_ok _ _ _).mp one
    rw [ho, ok_bind, pure_ok] at two
    cases o <;> simp [pure_ok] at one
    obtain ⟨rfl, rfl⟩ := one
    exact ⟨[], by simp, by simp, fun _ => rfl, by simp [← two]⟩
  | TNum t =>
    simp only [claim_pure, pure_bind, bind_pure] at one two
    obtain ⟨o, ho, one⟩ := (bind_ok _ _ _).mp one
    rw [ho, ok_bind, pure_ok] at two
    cases o <;> simp [pure_ok] at one
    obtain ⟨rfl, rfl⟩ := one
    exact ⟨[], by simp, by simp, fun _ => rfl, by simp [← two]⟩
  | TLocal x =>
    simp only [claim_pure, pure_bind, bind_pure] at one two
    obtain ⟨at1, hat1, one⟩ := (bind_ok _ _ _).mp one
    obtain ⟨o1, ho1, one⟩ := (bind_ok _ _ _).mp one
    obtain ⟨at2, hat2, two⟩ := (bind_ok _ _ _).mp two
    obtain ⟨o2, ho2, two⟩ := (bind_ok _ _ _).mp two
    have last : ∀ (l : List Named) (a : Int) (o : Option Text),
        Trellis.sub (Trellis.length l) 1 = some (.ok a) → «claims».«lookUp» l x a = some (.ok o) →
        o = look l x := by
      intro l a o ha ho
      have place : a = Trellis.length l - 1 := by
        unfold Trellis.sub at ha
        exact ((checked_eq_ok _ _).mp ha).2.symm
      have len := length_is l
      rw [lookUp_ok l x a o (by omega) ho, List.take_of_length_le (by omega)]
    have is1 := last _ _ _ hat1 ho1
    have is2 := last _ _ _ hat2 ho2
    cases o1 with
    | none => simp [pure_ok] at one
    | some w =>
      simp only [Option.map_some, pure_ok, Option.some.injEq] at one
      cases one
      rw [same.1 x v is1.symm] at is2
      subst is2
      simp only [Option.map_some, pure_ok] at two
      exact ⟨[], by simp, by simp, fun _ => rfl, by simp [← two]⟩
  | TNegate x =>
    simp only [claim_pure, pure_bind, bind_pure] at one two
    obtain ⟨f1, h1, one⟩ := (bind_ok _ _ _).mp one
    obtain ⟨f2, h2, two⟩ := (bind_ok _ _ _).mp two
    cases f1 with
    | none => simp [pure_ok] at one
    | some f1 =>
      obtain ⟨e1, v1⟩ := f1
      have ih := smaller x (by simp; omega) (by simpa [bnd, bndN] using good)
      obtain ⟨d, is1, src1, calm1, is2⟩ := ih env env2 e1 v1 f2 same h1 h2
      subst is1 is2
      dsimp only at one two
      obtain ⟨o, ho, one⟩ := (bind_ok _ _ _).mp one
      rw [ho, ok_bind, pure_ok] at two
      cases o <;> simp [pure_ok] at one
      obtain ⟨rfl, rfl⟩ := one
      exact ⟨d, rfl, src1, fun calm => calm1 (calm_negate _ _ _ calm), by simp [← two]⟩
  | TBinary op l r about =>
    simp only [claim_pure, pure_bind, bind_pure] at one two
    obtain ⟨f1, h1, one⟩ := (bind_ok _ _ _).mp one
    obtain ⟨f2, h2, two⟩ := (bind_ok _ _ _).mp two
    cases f1 with
    | none => simp [pure_ok] at one
    | some f1 =>
      obtain ⟨e1, v1⟩ := f1
      have ihl := smaller l (by simp; omega) (fun x hx => good x (by simp [bnd, bndN, hx]))
      obtain ⟨d, is1, src1, calm1, is2⟩ := ihl env env2 e1 v1 f2 same h1 h2
      subst is1 is2
      dsimp only at one two
      obtain ⟨g1, k1, one⟩ := (bind_ok _ _ _).mp one
      obtain ⟨g2, k2, two⟩ := (bind_ok _ _ _).mp two
      cases g1 with
      | none => simp [pure_ok] at one
      | some g1 =>
        obtain ⟨e3, v3⟩ := g1
        have ihr := smaller r (by simp; omega) (fun x hx => good x (by simp [bnd, bndN, hx]))
        obtain ⟨d', is3, src3, calm3, is4⟩ := ihr _ _ e3 v3 g2 (agree_append same d) k1 k2
        subst is3 is4
        dsimp only at one two
        obtain ⟨o, ho, one⟩ := (bind_ok _ _ _).mp one
        rw [ho, ok_bind, pure_ok] at two
        cases o <;> simp [pure_ok] at one
        obtain ⟨rfl, rfl⟩ := one
        refine ⟨d ++ d', by simp, ?_, fun calm => ?_, by simp [← two]⟩
        · intro b mem
          rcases List.mem_append.mp mem with mem | mem
          · exact src1 b mem
          · exact src3 b mem
        · have both := calm_binary _ _ _ _ _ _ calm
          rw [calm1 both.1, calm3 both.2]; rfl
  | TBuiltin name args about =>
    simp only [claim_pure, pure_bind, bind_pure] at one two
    obtain ⟨f1, h1, one⟩ := (bind_ok _ _ _).mp one
    obtain ⟨f2, h2, two⟩ := (bind_ok _ _ _).mp two
    have v1 := valuesOf_vals _ _ _ 0 _ _ (by omega) h1
    have v2 := valuesOf_vals _ _ _ 0 _ _ (by omega) h2
    simp only [Int.toNat_zero, List.drop_zero] at v1 v2
    cases f1 with
    | none => simp [pure_ok] at one
    | some f1 =>
      obtain ⟨e1, vs⟩ := f1
      obtain ⟨d, is1, src1, calm1, is2⟩ := under_vals m args
        (fun a mem => smaller a (by have := List.sizeOf_lt_of_mem mem; simp; omega) (fun x hx => good x (by
          simp only [bnd, bndN]; exact bnd_mem_L args a mem x hx))) env env2 e1 [] vs f2 same v1 v2
      subst is1 is2
      dsimp only at one two
      obtain ⟨number, hnumber⟩ := kind_pure name
      rw [kinds, hnumber, ok_bind] at one two
      cases number with
      | true =>
        simp only [ite_true] at one two
        obtain ⟨o, ho, one⟩ := (bind_ok _ _ _).mp one
        rw [ho, ok_bind, pure_ok] at two
        cases o <;> simp [pure_ok] at one
        obtain ⟨rfl, rfl⟩ := one
        exact ⟨d, rfl, src1, fun calm => calm1 (calm_builtin _ _ _ _ _ calm).2, by simp [← two]⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at one two
        obtain ⟨s1, hs1, one⟩ := (bind_ok _ _ _).mp one
        obtain ⟨o, ho, ran⟩ := (bind_ok _ _ _).mp one
        obtain ⟨s2, hs2, two⟩ := (bind_ok _ _ _).mp two
        have is1 := source_ok _ 0 _ _ (by omega) hs1
        have is2 := source_ok _ 0 _ _ (by omega) hs2
        simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at is1 is2
        have : s2 = s1 := by rw [is1, is2, src_append, src_append, same.2]
        subst this
        rw [ho, ok_bind] at two
        have c1 := called_ok _ _ _ ran
        have c2 := called_ok _ _ _ two
        cases o with
        | none => cases c1
        | some f =>
          simp only at c1 c2
          split at c1
          · rename_i fine
            simp only [fine, ite_true] at c2
            simp only [Option.some.injEq] at c1
            cases c1
            refine ⟨d ++ f.«assigned», by simp, ?_, fun calm => ?_, by simp [c2]⟩
            · intro b mem
              rcases List.mem_append.mp mem with mem | mem
              · exact src1 b mem
              · simpa using List.all_eq_true.mp fine b mem
            · have := (calm_builtin _ _ _ _ _ calm).1
              rw [hnumber] at this
              cases this
          · cases c1
  | TDirect id types args passed effects =>
    simp only [claim_pure, pure_bind, bind_pure] at one two
    obtain ⟨f1, h1, one⟩ := (bind_ok _ _ _).mp one
    obtain ⟨f2, h2, two⟩ := (bind_ok _ _ _).mp two
    have v1 := valuesOf_vals _ _ _ 0 _ _ (by omega) h1
    have v2 := valuesOf_vals _ _ _ 0 _ _ (by omega) h2
    simp only [Int.toNat_zero, List.drop_zero] at v1 v2
    cases f1 with
    | none => simp [pure_ok] at one
    | some f1 =>
      obtain ⟨e1, vs⟩ := f1
      obtain ⟨d, is1, src1, calm1, is2⟩ := under_vals m args
        (fun a mem => smaller a (by have := List.sizeOf_lt_of_mem mem; simp; omega) (fun x hx => good x (by
          simp only [bnd, bndN]; exact bnd_mem_L args a mem x hx))) env env2 e1 [] vs f2 same v1 v2
      subst is1 is2
      dsimp only at one two
      obtain ⟨s1, hs1, one⟩ := (bind_ok _ _ _).mp one
      obtain ⟨o, ho, ran⟩ := (bind_ok _ _ _).mp one
      obtain ⟨s2, hs2, two⟩ := (bind_ok _ _ _).mp two
      have is1 := source_ok _ 0 _ _ (by omega) hs1
      have is2 := source_ok _ 0 _ _ (by omega) hs2
      simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at is1 is2
      have : s2 = s1 := by rw [is1, is2, src_append, src_append, same.2]
      subst this
      rw [ho, ok_bind] at two
      have c1 := called_ok _ _ _ ran
      have c2 := called_ok _ _ _ two
      cases o with
      | none => cases c1
      | some f =>
        simp only at c1 c2
        split at c1
        · rename_i fine
          simp only [fine, ite_true] at c2
          simp only [Option.some.injEq] at c1
          cases c1
          refine ⟨d ++ f.«assigned», by simp, ?_, fun calm => (calm_direct _ _ _ _ _ _ _ calm).elim, by simp [c2]⟩
          intro b mem
          rcases List.mem_append.mp mem with mem | mem
          · exact src1 b mem
          · simpa using List.all_eq_true.mp fine b mem
        · cases c1
  | TLetIn bs result =>
    simp only [claim_pure, pure_bind, bind_pure] at one two
    obtain ⟨f1, h1, one⟩ := (bind_ok _ _ _).mp one
    obtain ⟨f2, h2, two⟩ := (bind_ok _ _ _).mp two
    have b1 := bind_bnds _ _ _ 0 _ (by omega) h1
    have b2 := bind_bnds _ _ _ 0 _ (by omega) h2
    simp only [Int.toNat_zero, List.drop_zero] at b1 b2
    cases f1 with
    | none => simp [pure_ok] at one
    | some e1 =>
      have inside : ∀ name value, (.«TFieldValue» name value : FV) ∈ bs →
          (∀ x ∈ bnd value, isCopy x = true) ∧ isCopy name = true := by
        intro name value mem
        have := bnd_mem_B bs name value mem
        exact ⟨fun x hx => good x (by simp [bnd, bndN, this.1 x hx]), good name (by simp [bnd, bndN, this.2])⟩
      obtain ⟨d, is1, is2, calm1⟩ := under_bnds m bs
        (fun name value mem => smaller value (by
          have := List.sizeOf_lt_of_mem mem
          simp at this ⊢; omega) (inside name value mem).1) env env2 e1 f2 same b1 b2
      subst is1 is2
      dsimp only at one two
      obtain ⟨g1, k1, one⟩ := (bind_ok _ _ _).mp one
      obtain ⟨g2, k2, two⟩ := (bind_ok _ _ _).mp two
      cases g1 with
      | none => simp [pure_ok] at one
      | some g1 =>
        obtain ⟨e3, v3⟩ := g1
        have ihr := smaller result (by simp; omega) (fun x hx => good x (by simp [bnd, bndN, hx]))
        obtain ⟨d', is3, src3, calm3, is4⟩ := ihr _ _ e3 v3 g2 (agree_append same d) k1 k2
        subst is3 is4
        dsimp only at one two
        obtain ⟨s1, hs1, one⟩ := (bind_ok _ _ _).mp one
        obtain ⟨s2, hs2, two⟩ := (bind_ok _ _ _).mp two
        have dropped : ∀ (p s : List Named),
            «claims».«source» (p ++ d ++ d') (Trellis.length p) p = some (.ok s) → s = p ++ (src d ++ d') := by
          intro p s hs
          have := source_ok _ _ _ _ (by rw [length_is]; omega) hs
          rw [this, length_is, Int.toNat_natCast, List.append_assoc, List.drop_left, src_append, src_source d' src3]
        have is1 := dropped _ _ hs1
        have is2 := dropped _ _ hs2
        simp only [pure_ok, Option.some.injEq] at one two
        cases one
        refine ⟨src d ++ d', is1, ?_, fun calm => ?_, by rw [← two, is2]⟩
        · intro b mem
          rcases List.mem_append.mp mem with mem | mem
          · have := (List.mem_filter.mp mem).2
            simpa using this
          · exact src3 b mem
        · have both := calm_let _ _ _ _ calm
          rw [calm1 both.1 (fun n v mem => (inside n v mem).2), calm3 both.2]; rfl
  | _ => simp [pure_ok] at one
theorem under (m : Meaning) (e : TE) (good : ∀ x ∈ bnd e, isCopy x = true) : Under m e := by
  induction size : sizeOf e using Nat.strongRecOn generalizing e with
  | _ n ih =>
    exact under_step m e (fun y small copies => ih (sizeOf y) (by omega) y copies rfl) good

/-! A number made another kind of number assigns nothing. -/

theorem given_keeps (m : Meaning) (e : TE) (env env' : List Named) (w : Text)
    (given : «inline».«isGiven» e = some (.ok true))
    (h : «claims».«valueOf» m e env = some (.ok (some ⟨env', w⟩))) : env' = env := by
  obtain ⟨line, kind, coercion, node⟩ := e
  cases coercion with
  | some c =>
    rw [«claims».«valueOf».eq_def] at h
    simp [pure_ok] at h
  | none =>
  have simple : ∀ (line kind) (x : TE) (node : «typed».«TNode») (env env' : List Named) (w : Text),
      (∃ t, node = .«TInt» t) ∨ (∃ t, node = .«TNum» t) →
      «claims».«valueOf» m (.«TExpr» line kind none node) env = some (.ok (some ⟨env', w⟩)) → env' = env := by
    intro line kind _ node env env' w which h
    rcases which with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    · rw [«claims».«valueOf».eq_def] at h
      dsimp only at h
      simp only [claim_pure, pure_bind, bind_pure] at h
      obtain ⟨o, ho, h⟩ := (bind_ok _ _ _).mp h
      cases o <;> simp [pure_ok] at h
      exact h.1.symm
  unfold «inline».«isGiven» at given
  try simp only [bind_pure, pure_bind] at given
  cases node with
  | TInt t => exact simple _ _ (.«TExpr» line kind none (.«TInt» t)) _ _ _ _ (Or.inl ⟨t, rfl⟩) h
  | TNum t => exact simple _ _ (.«TExpr» line kind none (.«TNum» t)) _ _ _ _ (Or.inr ⟨t, rfl⟩) h
  | TLocal x =>
    rw [«claims».«valueOf».eq_def] at h
    dsimp only at h
    simp only [claim_pure, pure_bind, bind_pure] at h
    obtain ⟨at1, hat1, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨o, ho, h⟩ := (bind_ok _ _ _).mp h
    cases o <;> simp [pure_ok] at h
    exact h.1.symm
  | TNegate x =>
    dsimp only at given
    try simp only [bind_pure] at given
    rw [«claims».«valueOf».eq_def] at h
    dsimp only at h
    simp only [claim_pure, pure_bind, bind_pure] at h
    obtain ⟨f, hf, h⟩ := (bind_ok _ _ _).mp h
    cases f with
    | none => simp [pure_ok] at h
    | some f =>
      obtain ⟨e1, v1⟩ := f
      dsimp only at h
      obtain ⟨o, ho, h⟩ := (bind_ok _ _ _).mp h
      cases o <;> simp [pure_ok] at h
      have : e1 = env := by
        obtain ⟨l2, k2, c2, n2⟩ := x
        unfold «inline».«isLiteral» at given
        try simp only [bind_pure, pure_bind] at given
        cases c2 with
        | some c =>
          rw [«claims».«valueOf».eq_def] at hf
          simp [pure_ok] at hf
        | none =>
          cases n2 with
          | TInt t => exact simple _ _ (.«TExpr» l2 k2 none (.«TInt» t)) _ _ _ _ (Or.inl ⟨t, rfl⟩) hf
          | TNum t => exact simple _ _ (.«TExpr» l2 k2 none (.«TNum» t)) _ _ _ _ (Or.inr ⟨t, rfl⟩) hf
          | _ => simp [«inline».«isCoerced», pure_ok] at given
      rw [← h.1, this]
  | _ => simp [pure_ok] at given

theorem given_all_keep (m : Meaning) (es : List TE) (env env' : List Named) (done vs : List Text)
    (given : ∀ e ∈ es, «inline».«isGiven» e = some (.ok true))
    (h : vals m es env done = some (.ok (some ⟨env', vs⟩))) : env' = env := by
  induction es generalizing env done with
  | nil =>
    simp only [vals, pure_ok, Option.some.injEq] at h
    cases h; rfl
  | cons a rest ih =>
    rw [vals] at h
    obtain ⟨f, hf, h⟩ := (bind_ok _ _ _).mp h
    cases f with
    | none => simp [pure_ok] at h
    | some f =>
      obtain ⟨e1, v1⟩ := f
      dsimp only at h
      have same := given_keeps m a env e1 v1 (given a (by simp)) hf
      rw [same] at h
      exact ih _ _ (fun e mem => given e (List.mem_cons_of_mem _ mem)) h

theorem conversion_keeps (m : Meaning) (e : TE) (env env' : List Named) (w : Text)
    (conversion : «inline».«isConversion» e = some (.ok true))
    (h : «claims».«valueOf» m e env = some (.ok (some ⟨env', w⟩))) : env' = env := by
  obtain ⟨line, kind, coercion, node⟩ := e
  cases coercion with
  | some c =>
    rw [«claims».«valueOf».eq_def] at h
    simp [pure_ok] at h
  | none =>
  unfold «inline».«isConversion» at conversion
  simp only [«inline».«isCoerced», bind_pure, pure_bind, Bool.false_eq_true, ite_false] at conversion
  cases node with
  | TBuiltin name args about =>
    dsimp only at conversion
    obtain ⟨number, hnumber, conversion⟩ := (bind_ok _ _ _).mp conversion
    cases number with
    | false => simp [pure_ok] at conversion
    | true =>
      simp only [ite_true, bind_pure] at conversion
      have given := all_ok _ _ conversion
      rw [«claims».«valueOf».eq_def] at h
      dsimp only at h
      simp only [claim_pure, pure_bind, bind_pure] at h
      obtain ⟨f, hf, ran⟩ := (bind_ok _ _ _).mp h
      have v1 := valuesOf_vals _ _ _ 0 _ _ (by omega) hf
      simp only [Int.toNat_zero, List.drop_zero] at v1
      cases f with
      | none => simp [pure_ok] at ran
      | some f =>
        obtain ⟨e1, vs⟩ := f
        have := given_all_keep m args env e1 [] vs given v1
        subst this
        try dsimp only at ran
        rw [kinds, hnumber, ok_bind] at ran
        simp only [ite_true] at ran
        obtain ⟨o, ho, last⟩ := (bind_ok _ _ _).mp ran
        cases o <;> simp [pure_ok] at last
        exact last.1.symm
  | _ => simp [pure_ok] at conversion

def bndB_names : List FV → List Text
  | [] => []
  | .«TFieldValue» name _ :: rest => name :: bndB_names rest

/-- Bindings of conversions bind their names and nothing else, wherever the same is read. -/
theorem conversions (m : Meaning) (bs : List FV) (env env' : List Named)
    (lifted : ∀ name value, (.«TFieldValue» name value : FV) ∈ bs →
      «inline».«isConversion» value = some (.ok true) ∧ (∀ x ∈ bnd value, isCopy x = true))
    (h : bnds m bs env = some (.ok (some env'))) :
    ∃ more, env' = env ++ more ∧ names more = bndB_names bs ∧
      ∀ env2, Agree env env2 → ∀ r, bnds m bs env2 = some (.ok r) → r = some (env2 ++ more) := by
  induction bs generalizing env with
  | nil =>
    simp only [bnds, pure_ok, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, rfl, fun env2 _ r two => by simp only [bnds, pure_ok] at two; simp [← two]⟩
  | cons a rest ih =>
    obtain ⟨name, value⟩ := a
    rw [bnds] at h
    obtain ⟨f, hf, h⟩ := (bind_ok _ _ _).mp h
    cases f with
    | none => simp [pure_ok] at h
    | some f =>
      obtain ⟨e1, v1⟩ := f
      have mine := lifted name value (by simp)
      have kept := conversion_keeps m value env e1 v1 mine.1 hf
      subst e1
      dsimp only at h
      obtain ⟨more, is, named, again⟩ := ih (env ++ [⟨name, v1⟩])
        (fun n v mem => lifted n v (List.mem_cons_of_mem _ mem)) h
      refine ⟨⟨name, v1⟩ :: more, by simp [is], by simp [bndB_names, ← named, names], ?_⟩
      intro env2 same r two
      rw [bnds] at two
      obtain ⟨g, hg, two⟩ := (bind_ok _ _ _).mp two
      obtain ⟨d, is1, _, _, is2⟩ := under m value mine.2 env env2 env v1 g same hf hg
      have : d = [] := by
        have := congrArg List.length is1
        simp only [List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst this
      subst is2
      simp only [List.append_nil] at two
      have := again _ (agree_append same _) r two
      simpa using this

theorem names_bndB (bs : List FV) : ∀ x ∈ bndB_names bs, x ∈ bndB bs := by
  induction bs with
  | nil => intro x h; cases h
  | cons a rest ih =>
    obtain ⟨n, v⟩ := a
    intro x h
    rw [bndB_names] at h
    rw [bndB, bndF, List.mem_append]
    rcases List.mem_cons.mp h with c | c
    · exact Or.inl (by simp [c])
    · exact Or.inr (ih x c)

/-! `lift`, an argument at a time. -/

def nm (k : Int) : Text := (text "#" ++ ofInt k) ++ text ".number"

theorem nm_copy (k : Int) : isCopy (nm k) = true := by
  unfold nm; rw [hash_is]; rfl

/-- What has been lifted so far works out what the arguments so far did. -/
def Lifts (m : Meaning) (env : List Named) (F : List FV) (A : List TE) (vs : List Text)
    (more B : List Named) : Prop :=
  (∀ r, bnds m F env = some (.ok r) → r = some (env ++ B)) ∧
  (∀ env2, Agree (env ++ B) env2 → ∀ r, vals m A env2 [] = some (.ok r) → r = some ⟨env2 ++ more, vs⟩) ∧
  (∀ b ∈ B, isCopy b.«name» = true) ∧ (∀ x ∈ names B, x ∉ names env)

theorem all_lifted {σ ε : Type} (list : List FV) (s s' : σ) (r : Bool)
    (h : (Trellis.all (m := E σ ε) list (fun one_ => do pure (← «inline».«isLifted» one_))) s = some (.ok r, s')) :
    s' = s ∧ (r = true → ∀ x ∈ list, «inline».«isLifted» x = some (.ok true)) := by
  unfold Trellis.all at h
  induction list generalizing s with
  | nil =>
    simp only [List.allM, pure_run] at h
    cases h
    exact ⟨rfl, by simp⟩
  | cons a rest ih =>
    simp only [List.allM, bind_pure] at h
    obtain ⟨b, u, hb, h⟩ := then_ok h
    have := lift_state hb
    subst this
    have hb := lifted_ok hb
    cases b with
    | false =>
      simp only [pure_run] at h
      cases h
      exact ⟨rfl, fun c => by cases c⟩
    | true =>
      obtain ⟨one, two⟩ := ih _ (by simpa using h)
      refine ⟨one, fun c x mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact hb
      · exact two c x mem

theorem isLifted_conversion (name : Text) (value : TE)
    (h : «inline».«isLifted» (.«TFieldValue» name value) = some (.ok true)) :
    «inline».«isConversion» value = some (.ok true) := by
  unfold «inline».«isLifted» at h
  simp only [bind_pure] at h
  obtain ⟨ends, _, h⟩ := (bind_ok _ _ _).mp h
  cases ends with
  | false => simp [pure_ok] at h
  | true => simpa using h

theorem coercion_none (m : Meaning) (line kind) (coercion : Option «typed».«Coercion») (node)
    (env env' : List Named) (v : Text)
    (h : «claims».«valueOf» m (.«TExpr» line kind coercion node) env = some (.ok (some ⟨env', v⟩))) :
    coercion = none := by
  cases coercion with
  | none => rfl
  | some c =>
    rw [«claims».«valueOf».eq_def] at h
    simp [pure_ok] at h

theorem step {σ ε : Type} (C : «inline».«Copies».Ops σ ε) (cnt : σ → Int)
    (next : ∀ s n s1, C.«next» () s = some (.ok n, s1) → n = cnt s + 1 ∧ cnt s1 = n)
    (m : Meaning) (env : List Named) (arg : TE)
    (smaller : ∀ y : TE, sizeOf y < sizeOf arg →
      (∀ x ∈ bnd y, isCopy x = true) → (bnd y).Nodup →
      ∀ F A q vs more B H δ v s done2 s2,
        Lifts m env F A vs more B → Agree (env ++ H) (env ++ B) → (q = true → more = []) →
        «claims».«valueOf» m y (env ++ H ++ more) = some (.ok (some ⟨env ++ H ++ more ++ δ, v⟩)) →
        (∀ x ∈ bnd y, x ∉ names env ∧ x ∉ names B) →
        (nm (cnt s + 1) ∉ names env ∧ nm (cnt s + 1) ∉ names B ∧ nm (cnt s + 1) ∉ bnd y) →
        «inline».«lift» C ⟨A, F, q⟩ y s = some (.ok done2, s2) →
        ∃ B', Lifts m env done2.«first» done2.«args» (vs ++ [v]) (more ++ δ) (B ++ B') ∧
          (done2.«quiet» = true → more ++ δ = []) ∧ (cnt s2 = cnt s ∨ cnt s2 = cnt s + 1) ∧
          (∀ x ∈ names B', x ∈ bnd y ∨ (x = nm (cnt s + 1) ∧ cnt s2 = cnt s + 1)))
    (good : ∀ x ∈ bnd arg, isCopy x = true) (once : (bnd arg).Nodup)
    (F : List FV) (A : List TE) (q : Bool) (vs : List Text) (more B H δ : List Named) (v : Text)
    (s : σ) (done2 : Done) (s2 : σ)
    (inv : Lifts m env F A vs more B) (reads : Agree (env ++ H) (env ++ B)) (quiet : q = true → more = [])
    (value : «claims».«valueOf» m arg (env ++ H ++ more) = some (.ok (some ⟨env ++ H ++ more ++ δ, v⟩)))
    (fresh : ∀ x ∈ bnd arg, x ∉ names env ∧ x ∉ names B)
    (newer : nm (cnt s + 1) ∉ names env ∧ nm (cnt s + 1) ∉ names B ∧ nm (cnt s + 1) ∉ bnd arg)
    (lifted : «inline».«lift» C ⟨A, F, q⟩ arg s = some (.ok done2, s2)) :
    ∃ B', Lifts m env done2.«first» done2.«args» (vs ++ [v]) (more ++ δ) (B ++ B') ∧
      (done2.«quiet» = true → more ++ δ = []) ∧ (cnt s2 = cnt s ∨ cnt s2 = cnt s + 1) ∧
      (∀ x ∈ names B', x ∈ bnd arg ∨ (x = nm (cnt s + 1) ∧ cnt s2 = cnt s + 1)) := by
  obtain ⟨line, kind, coercion, node⟩ := arg
  have none' := coercion_none m _ _ _ _ _ _ _ value
  subst none'
  -- what the argument does wherever it reads the same
  have elsewhere : ∀ env2, Agree (env ++ B ++ more) env2 → ∀ r,
      «claims».«valueOf» m (.«TExpr» line kind none node) env2 = some (.ok r) →
      r = some ⟨env2 ++ δ, v⟩ ∧ (∀ b ∈ δ, isCopy b.«name» = false)
        ∧ (Calm (.«TExpr» line kind none node) → δ = []) := by
    intro env2 same r two
    obtain ⟨d, is, nonhash, calm, result⟩ := under m _ good _ env2 _ v r
      (agree_trans (agree_append reads more) same) value two
    have : d = δ := (List.append_cancel_left is).symm
    subst this
    exact ⟨result, nonhash, calm⟩
  have self : (∀ b ∈ δ, isCopy b.«name» = false) ∧ (Calm (.«TExpr» line kind none node) → δ = []) := by
    obtain ⟨d, is, nonhash, calm, _⟩ := under m _ good _ _ _ v _ (agree_refl _) value value
    have : d = δ := (List.append_cancel_left is).symm
    subst this
    exact ⟨nonhash, calm⟩
  -- the argument left where it is
  have kept : ∀ calm : Bool, (calm = true → q = true ∧ Calm (.«TExpr» line kind none node)) →
      ∃ B', Lifts m env F (A ++ [.«TExpr» line kind none node]) (vs ++ [v]) (more ++ δ) (B ++ B') ∧
        (calm = true → more ++ δ = []) ∧ (cnt s = cnt s ∨ cnt s = cnt s + 1) ∧
        (∀ x ∈ names B', x ∈ bnd (.«TExpr» line kind none node) ∨ (x = nm (cnt s + 1) ∧ cnt s = cnt s + 1)) := by
    intro calm why
    refine ⟨[], ?_, fun c => ?_, Or.inl rfl, by simp [names]⟩
    · rw [List.append_nil]
      refine ⟨inv.1, fun env2 same r h => ?_, inv.2.2⟩
      obtain ⟨o, ho, after⟩ := vals_append _ _ _ _ _ _ h
      have := inv.2.1 env2 same o ho
      subst this
      dsimp only at after
      rw [vals] at after
      obtain ⟨f, hf, after⟩ := (bind_ok _ _ _).mp after
      have got := (elsewhere _ (agree_append same more) f hf).1
      subst got
      dsimp only at after
      rw [vals, pure_ok] at after
      rw [← after, List.append_assoc]
    · rw [quiet (why c).1, self.2 (why c).2]; rfl
  rw [«inline».«lift».eq_def] at lifted
  dsimp only at lifted
  have stays : ∀ calm : Bool, (calm = true → q = true ∧ Calm (.«TExpr» line kind none node)) →
      done2 = ⟨A ++ [.«TExpr» line kind none node], F, calm⟩ → s2 = s →
      ∃ B', Lifts m env done2.«first» done2.«args» (vs ++ [v]) (more ++ δ) (B ++ B') ∧
        (done2.«quiet» = true → more ++ δ = []) ∧ (cnt s2 = cnt s ∨ cnt s2 = cnt s + 1) ∧
        (∀ x ∈ names B', x ∈ bnd (.«TExpr» line kind none node) ∨ (x = nm (cnt s + 1) ∧ cnt s2 = cnt s + 1)) := by
    intro calm why d t
    subst d
    rw [t]
    exact kept calm why
  have coerced : «inline».«isCoerced» (none : Option «typed».«Coercion») = pure false := rfl
  cases q with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, pure_bind, pure_run] at lifted
    cases lifted
    exact stays false (fun c => by cases c) rfl rfl
  | true =>
  have empty : more = [] := quiet rfl
  simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, pure_bind] at lifted
  obtain ⟨calm, u1, hcalm, lifted⟩ := then_ok lifted
  have at1 := lift_state hcalm
  rw [at1] at lifted
  have why : calm = true → true = true ∧ Calm (.«TExpr» line kind none node) :=
    fun yes => ⟨rfl, Or.inl (by rw [lifted_ok hcalm, yes])⟩
  obtain ⟨wrapped, u2, hco, lifted⟩ := then_ok lifted
  have at2 := lift_state hco
  rw [at2] at lifted
  rw [coerced] at hco
  have no : wrapped = false := by cases lifted_ok hco; rfl
  rw [no] at lifted
  simp only [Bool.false_eq_true, ite_false] at lifted
  obtain ⟨conversion, u3, hconversion, lifted⟩ := then_ok lifted
  have at3 := lift_state hconversion
  rw [at3] at lifted
  have hconversion := lifted_ok hconversion
  cases conversion with
  | true =>
    simp only [ite_true] at lifted
    obtain ⟨n, u4, hn, lifted⟩ := then_ok lifted
    obtain ⟨hn1, hn2⟩ := next _ _ _ hn
    simp only [pure_run] at lifted
    cases lifted
    have name_is : (text "#" ++ ofInt n) ++ text ".number" = nm (cnt s + 1) := by rw [hn1]; rfl
    simp only [name_is]
    subst empty
    have keeps : env ++ H ++ [] ++ δ = env ++ H ++ [] :=
      conversion_keeps m _ _ _ _ hconversion value
    have dnil : δ = [] := List.append_cancel_left (keeps.trans (List.append_nil _).symm)
    subst dnil
    have new : Agree (env ++ B) (env ++ B ++ [⟨nm (cnt s + 1), v⟩]) := by
      refine agree_more _ _ (by simp [nm_copy]) (fun x mem => ?_)
      simp only [names, List.map_cons, List.map_nil, List.mem_singleton] at mem
      subst mem
      unfold names
      rw [List.map_append, List.mem_append]
      rintro (c | c)
      · exact newer.1 c
      · exact newer.2.1 c
    refine ⟨[⟨nm (cnt s + 1), v⟩], ⟨?_, ?_, ?_, ?_⟩, fun _ => rfl, Or.inr (by rw [hn2, hn1]), ?_⟩
    · intro r h
      obtain ⟨o, ho, after⟩ := bnds_append _ _ _ _ _ h
      have := inv.1 o ho
      subst this
      dsimp only at after
      rw [bnds] at after
      obtain ⟨f, hf, after⟩ := (bind_ok _ _ _).mp after
      have got := (elsewhere _ (agree_refl _) f (by simpa using hf)).1
      subst got
      dsimp only at after
      rw [bnds, pure_ok] at after
      simp [← after]
    · intro env2 same r h
      have before : Agree (env ++ B) env2 := agree_trans new (by simpa using same)
      obtain ⟨o, ho, after⟩ := vals_append _ _ _ _ _ _ h
      have := inv.2.1 env2 before o ho
      subst this
      dsimp only at after
      rw [vals] at after
      obtain ⟨f, hf, after⟩ := (bind_ok _ _ _).mp after
      have found : look env2 (nm (cnt s + 1)) = some v := by
        refine same.1 _ _ ?_
        rw [← List.append_assoc, look_append]
        simp [look]
      have read : f = some ⟨env2 ++ [], v⟩ := by
        rw [«claims».«valueOf».eq_def] at hf
        dsimp only at hf
        simp only [claim_pure, pure_bind, bind_pure, List.append_nil] at hf ⊢
        obtain ⟨at1, hat1, hf⟩ := (bind_ok _ _ _).mp hf
        obtain ⟨o1, ho1, hf⟩ := (bind_ok _ _ _).mp hf
        have place : at1 = Trellis.length env2 - 1 := by
          unfold Trellis.sub at hat1
          exact ((checked_eq_ok _ _).mp hat1).2.symm
        have len := length_is env2
        have := lookUp_ok env2 _ at1 o1 (by omega) ho1
        rw [List.take_of_length_le (by omega), found] at this
        subst this
        simp only [Option.map_some, pure_ok] at hf
        exact hf.symm
      subst read
      dsimp only at after
      rw [vals, pure_ok] at after
      simp [← after]
    · intro b mem
      rcases List.mem_append.mp mem with mem | mem
      · exact inv.2.2.1 b mem
      · rw [List.mem_singleton] at mem; subst mem; exact nm_copy _
    · intro x mem
      unfold names at mem ⊢
      rw [List.map_append, List.mem_append] at mem
      rcases mem with mem | mem
      · exact inv.2.2.2 x mem
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at mem
        subst mem
        exact newer.1
    · intro x mem
      simp only [names, List.map_cons, List.map_nil, List.mem_singleton] at mem
      exact Or.inr ⟨mem, by rw [hn2, hn1]⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at lifted
    cases node with
    | TLetIn bs result =>
      dsimp only at lifted
      obtain ⟨every, u6, hevery, lifted⟩ := then_ok lifted
      obtain ⟨same_state, each⟩ := all_lifted bs _ _ _ (by simpa using hevery)
      rw [same_state] at lifted
      cases every with
      | false =>
        simp only [Bool.false_eq_true, ite_false, pure_run] at lifted
        cases lifted
        exact stays calm why rfl rfl
      | true =>
        simp only [ite_true] at lifted
        subst empty
        -- the inner copy's bindings, then its result
        have inside : ∀ name value, (.«TFieldValue» name value : FV) ∈ bs →
            «inline».«isConversion» value = some (.ok true) ∧ (∀ x ∈ bnd value, isCopy x = true) := by
          intro name value mem
          refine ⟨isLifted_conversion name value (each rfl _ mem), fun x hx => ?_⟩
          exact good x (by simp [bnd, bndN, (bnd_mem_B bs name value mem).1 x hx])
        rw [«claims».«valueOf».eq_def] at value
        dsimp only at value
        simp only [claim_pure, pure_bind, bind_pure, List.append_nil] at value
        obtain ⟨f1, h1, value⟩ := (bind_ok _ _ _).mp value
        have b1 := bind_bnds _ _ _ 0 _ (by omega) h1
        simp only [Int.toNat_zero, List.drop_zero] at b1
        cases f1 with
        | none => simp [pure_ok] at value
        | some e1 =>
          obtain ⟨Cs, e1is, named, again⟩ := conversions m bs _ e1 inside b1
          subst e1is
          dsimp only at value
          obtain ⟨g, hg, value⟩ := (bind_ok _ _ _).mp value
          cases g with
          | none => simp [pure_ok] at value
          | some g =>
            obtain ⟨e3, v3⟩ := g
            dsimp only at value
            obtain ⟨sr, hsr, value⟩ := (bind_ok _ _ _).mp value
            simp only [pure_ok, Option.some.injEq] at value
            injection value with envis vis
            subst vis
            have resultgood : ∀ x ∈ bnd result, isCopy x = true :=
              fun x hx => good x (by simp [bnd, bndN, hx])
            obtain ⟨dr, e3is, nonhash, _, _⟩ := under m result resultgood _ _ e3 v3 _ (agree_refl _) hg hg
            have dis : dr = δ := by
              have := source_ok _ _ _ _ (by rw [length_is]; omega) hsr
              rw [envis, e3is, length_is, Int.toNat_natCast, List.append_assoc (env ++ H), List.drop_left,
                src_append, src_source dr nonhash] at this
              have copies : src Cs = [] := by
                refine src_copies _ (fun b mem => ?_)
                have : b.«name» ∈ names Cs := List.mem_map.mpr ⟨b, mem, rfl⟩
                rw [named] at this
                refine good _ ?_
                simp only [bnd, bndN, List.mem_append]
                exact Or.inl (names_bndB bs _ this)
              rw [copies, List.nil_append] at this
              exact (List.append_cancel_left this).symm
            subst dis
            have both : (bndB bs ++ bnd result).Nodup := by simpa [bnd, bndN] using once
            have parts := List.nodup_append.mp both
            have Cs_in : ∀ x ∈ names Cs, x ∈ bndB bs := fun x mem => names_bndB bs x (by rw [← named]; exact mem)
            have Cs_arg : ∀ x ∈ names Cs, x ∈ bnd (.«TExpr» line kind none (.«TLetIn» bs result)) :=
              fun x mem => by simp [bnd, bndN, Cs_in x mem]
            have Cs_copy : ∀ b ∈ Cs, isCopy b.«name» = true :=
              fun b mem => good _ (Cs_arg _ (List.mem_map.mpr ⟨b, mem, rfl⟩))
            have grown : Agree (env ++ B) (env ++ B ++ Cs) := by
              refine agree_more _ _ Cs_copy (fun x mem => ?_)
              unfold names
              rw [List.map_append, List.mem_append]
              rintro (c | c)
              · exact (fresh x (Cs_arg x mem)).1 c
              · exact (fresh x (Cs_arg x mem)).2 c
            have longer : Lifts m env (F ++ bs) A vs [] (B ++ Cs) := by
              refine ⟨fun r h => ?_, fun env2 same r h => ?_, fun b mem => ?_, fun x mem => ?_⟩
              · obtain ⟨o, ho, after⟩ := bnds_append _ _ _ _ _ h
                have := inv.1 o ho
                subst this
                dsimp only at after
                rw [again _ reads r after, List.append_assoc]
              · rw [← List.append_assoc] at same
                exact inv.2.1 env2 (agree_trans grown same) r h
              · rcases List.mem_append.mp mem with mem | mem
                · exact inv.2.2.1 b mem
                · exact Cs_copy b mem
              · unfold names at mem
                rw [List.map_append, List.mem_append] at mem
                rcases mem with mem | mem
                · exact inv.2.2.2 x mem
                · exact (fresh x (Cs_arg x mem)).1
            have reads' : Agree (env ++ (H ++ Cs)) (env ++ (B ++ Cs)) := by
              rw [← List.append_assoc, ← List.append_assoc]
              exact agree_append reads Cs
            have value' : «claims».«valueOf» m result (env ++ (H ++ Cs) ++ [])
                = some (.ok (some ⟨env ++ (H ++ Cs) ++ [] ++ dr, v3⟩)) := by
              rw [e3is] at hg
              simpa only [List.append_nil, List.append_assoc] using hg
            have fresh' : ∀ x ∈ bnd result, x ∉ names env ∧ x ∉ names (B ++ Cs) := by
              intro x mem
              have inarg : x ∈ bnd (.«TExpr» line kind none (.«TLetIn» bs result)) := by
                simp [bnd, bndN, mem]
              refine ⟨(fresh x inarg).1, ?_⟩
              unfold names
              rw [List.map_append, List.mem_append]
              rintro (c | c)
              · exact (fresh x inarg).2 c
              · exact parts.2.2 x (Cs_in x c) x mem rfl
            have newer' : nm (cnt s + 1) ∉ names env ∧ nm (cnt s + 1) ∉ names (B ++ Cs)
                ∧ nm (cnt s + 1) ∉ bnd result := by
              refine ⟨newer.1, ?_, fun c => newer.2.2 (by simp [bnd, bndN, c])⟩
              unfold names
              rw [List.map_append, List.mem_append]
              rintro (c | c)
              · exact newer.2.1 c
              · exact newer.2.2 (Cs_arg _ c)
            simp only [bind_pure] at lifted
            obtain ⟨B', l1, l2, l3, l4⟩ := smaller result (by simp; omega) resultgood parts.2.1
              (F ++ bs) A true vs [] (B ++ Cs) (H ++ Cs) dr v3 s done2 s2 longer reads' (fun _ => rfl)
              value' fresh' newer' lifted
            refine ⟨Cs ++ B', by simpa only [List.append_assoc] using l1, l2, l3, fun x mem => ?_⟩
            unfold names at mem
            rw [List.map_append, List.mem_append] at mem
            rcases mem with mem | mem
            · exact Or.inl (Cs_arg x mem)
            · rcases l4 x mem with c | c
              · exact Or.inl (by simp [bnd, bndN, c])
              · exact Or.inr c
    | _ =>
      dsimp only at lifted
      simp only [pure_run] at lifted
      cases lifted
      exact stays calm why rfl rfl

theorem lift_one {σ ε : Type} (C : «inline».«Copies».Ops σ ε) (cnt : σ → Int)
    (next : ∀ s n s1, C.«next» () s = some (.ok n, s1) → n = cnt s + 1 ∧ cnt s1 = n)
    (m : Meaning) (env : List Named) (arg : TE)
    (good : ∀ x ∈ bnd arg, isCopy x = true) (once : (bnd arg).Nodup)
    (F : List FV) (A : List TE) (q : Bool) (vs : List Text) (more B H δ : List Named) (v : Text)
    (s : σ) (done2 : Done) (s2 : σ)
    (inv : Lifts m env F A vs more B) (reads : Agree (env ++ H) (env ++ B)) (quiet : q = true → more = [])
    (value : «claims».«valueOf» m arg (env ++ H ++ more) = some (.ok (some ⟨env ++ H ++ more ++ δ, v⟩)))
    (fresh : ∀ x ∈ bnd arg, x ∉ names env ∧ x ∉ names B)
    (newer : nm (cnt s + 1) ∉ names env ∧ nm (cnt s + 1) ∉ names B ∧ nm (cnt s + 1) ∉ bnd arg)
    (lifted : «inline».«lift» C ⟨A, F, q⟩ arg s = some (.ok done2, s2)) :
    ∃ B', Lifts m env done2.«first» done2.«args» (vs ++ [v]) (more ++ δ) (B ++ B') ∧
      (done2.«quiet» = true → more ++ δ = []) ∧ (cnt s2 = cnt s ∨ cnt s2 = cnt s + 1) ∧
      (∀ x ∈ names B', x ∈ bnd arg ∨ (x = nm (cnt s + 1) ∧ cnt s2 = cnt s + 1)) := by
  induction size : sizeOf arg using Nat.strongRecOn generalizing arg F A q vs more B H δ v s done2 s2 with
  | _ n ih =>
    refine step C cnt next m env arg ?_ good once F A q vs more B H δ v s done2 s2 inv reads quiet value
      fresh newer lifted
    intro y small g o F A q vs more B H δ v s done2 s2 inv reads quiet value fresh newer lifted
    exact ih (sizeOf y) (by omega) y g o F A q vs more B H δ v s done2 s2 inv reads quiet value fresh
      newer lifted rfl

theorem lift_all {σ ε : Type} (C : «inline».«Copies».Ops σ ε) (cnt : σ → Int)
    (next : ∀ s n s1, C.«next» () s = some (.ok n, s1) → n = cnt s + 1 ∧ cnt s1 = n)
    (m : Meaning) (env : List Named) (rest : List TE)
    (good : ∀ x ∈ bndL rest, isCopy x = true) (once : (bndL rest).Nodup)
    (F : List FV) (A : List TE) (q : Bool) (vs vs' : List Text) (more B envF : List Named)
    (s : σ) (done2 : Done) (s2 : σ)
    (inv : Lifts m env F A vs more B) (quiet : q = true → more = []) (nonhash : ∀ b ∈ more, isCopy b.«name» = false)
    (values : vals m rest (env ++ more) vs = some (.ok (some ⟨envF, vs'⟩)))
    (fresh : ∀ x ∈ bndL rest, x ∉ names env ∧ x ∉ names B)
    (newer : ∀ k, cnt s < k → k ≤ cnt s + rest.length →
      nm k ∉ names env ∧ nm k ∉ names B ∧ nm k ∉ bndL rest)
    (apart : ∀ i j, cnt s < i → i ≤ cnt s + rest.length → cnt s < j → j ≤ cnt s + rest.length →
      nm i = nm j → i = j)
    (lifted : (List.foldlM (m := E σ ε) (fun done_ arg_ => «inline».«lift» C done_ arg_) ⟨A, F, q⟩ rest) s
      = some (.ok done2, s2)) :
    ∃ B' more', Lifts m env done2.«first» done2.«args» vs' more' B' ∧ envF = env ++ more'
      ∧ (∀ b ∈ more', isCopy b.«name» = false) := by
  induction rest generalizing F A q vs more B s with
  | nil =>
    simp only [List.foldlM_nil, pure_run] at lifted
    cases lifted
    simp only [vals, pure_ok, Option.some.injEq] at values
    cases values
    exact ⟨B, more, inv, rfl, nonhash⟩
  | cons a rest ih =>
    rw [List.foldlM_cons] at lifted
    obtain ⟨done1, s1, one, lifted⟩ := then_ok lifted
    rw [vals] at values
    obtain ⟨f, hf, values⟩ := (bind_ok _ _ _).mp values
    cases f with
    | none => simp [pure_ok] at values
    | some f =>
      obtain ⟨e1, v⟩ := f
      dsimp only at values
      have agood : ∀ x ∈ bnd a, isCopy x = true := fun x hx => good x (by simp [bndL, hx])
      have parts := List.nodup_append.mp (show (bnd a ++ bndL rest).Nodup by simpa [bndL] using once)
      obtain ⟨δ, e1is, dnon, _, _⟩ := under m a agood _ _ e1 v _ (agree_refl _) hf hf
      subst e1is
      have len : ((a :: rest).length : Int) = rest.length + 1 := by simp
      have afresh : ∀ x ∈ bnd a, x ∉ names env ∧ x ∉ names B :=
        fun x hx => fresh x (by simp [bndL, hx])
      have mine := newer (cnt s + 1) (by omega) (by omega)
      have start : Agree (env ++ []) (env ++ B) := by
        rw [List.append_nil]
        exact agree_more _ _ inv.2.2.1 inv.2.2.2
      obtain ⟨B1, inv1, quiet1, count, named⟩ := lift_one C cnt next m env a agood parts.1 F A q vs more B [] δ v
        s done1 s1 inv start quiet (by simpa using hf) afresh
        ⟨mine.1, mine.2.1, fun c => mine.2.2 (by simp [bndL, c])⟩ one
      have grew : cnt s ≤ cnt s1 ∧ cnt s1 ≤ cnt s + 1 := by rcases count with c | c <;> omega
      have out : ∀ x ∈ names (B ++ B1), x ∈ names B ∨ x ∈ bnd a ∨ (x = nm (cnt s + 1) ∧ cnt s1 = cnt s + 1) := by
        intro x mem
        unfold names at mem
        rw [List.map_append, List.mem_append] at mem
        rcases mem with mem | mem
        · exact Or.inl mem
        · exact Or.inr (named x mem)
      refine ih (fun x hx => good x (by simp [bndL, hx])) parts.2.1 done1.«first» done1.«args» done1.«quiet»
        (vs ++ [v]) (more ++ δ) (B ++ B1) s1 inv1 quiet1 ?_ (by simpa [List.append_assoc] using values)
        ?_ ?_ ?_ lifted
      · intro b mem
        rcases List.mem_append.mp mem with mem | mem
        · exact nonhash b mem
        · exact dnon b mem
      · intro x hx
        refine ⟨(fresh x (by simp [bndL, hx])).1, fun c => ?_⟩
        rcases out x c with c | c | ⟨c, _⟩
        · exact (fresh x (by simp [bndL, hx])).2 c
        · exact parts.2.2 x c x hx rfl
        · exact mine.2.2 (by rw [← c]; simp [bndL, hx])
      · intro k low high
        have old := newer k (by omega) (by omega)
        refine ⟨old.1, fun c => ?_, fun c => old.2.2 (by simp [bndL, c])⟩
        rcases out _ c with c | c | ⟨c, used⟩
        · exact old.2.1 c
        · exact old.2.2 (by simp [bndL, c])
        · have := apart k (cnt s + 1) (by omega) (by omega) (by omega) (by omega) c
          omega
      · intro i j il ih' jl jh same
        exact apart i j (by omega) (by omega) (by omega) (by omega) same

/-! The claim's checks of names. -/

theorem has_ok (list : List Text) (name : Text) (at' : Int) (low : 0 ≤ at')
    (h : «claims».«has» list name at' = some (.ok false)) : name ∉ list.drop at'.toNat := by
  induction size : list.length - at'.toNat generalizing at' with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length list := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«has»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    have got := (index_ok _ _ _ hhere).2
    rw [drop_of_get _ _ _ got]
    cases e : here == name
    · simp only [e, Bool.false_eq_true, ite_false, bind_pure] at h
      obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
      cases add_ok _ _ _ hsum
      have next : (at' + 1).toNat = at'.toNat + 1 := by omega
      have := ih (at' + 1) (by omega) h (by omega)
      rw [next] at this
      have differ : name ≠ here := fun same => by simp [same] at e
      simp [differ, this]
    · simp [e, pure_ok] at h

theorem differ_ok (list : List Text) (at' : Int) (low : 0 ≤ at')
    (h : «claims».«differ» list at' = some (.ok true)) : (list.drop at'.toNat).Nodup := by
  induction size : list.length - at'.toNat generalizing at' with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length list := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«differ»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    have got := (index_ok _ _ _ hhere).2
    rw [drop_of_get _ _ _ got]
    obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ hsum
    obtain ⟨again, hagain, h⟩ := (bind_ok _ _ _).mp h
    cases again
    · simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
      cases add_ok _ _ _ hsum
      have next : (at' + 1).toNat = at'.toNat + 1 := by omega
      have rest := ih (at' + 1) (by omega) h (by omega)
      have fresh := has_ok _ _ _ (by omega) hagain
      rw [next] at rest fresh
      exact List.nodup_cons.mpr ⟨fresh, rest⟩
    · simp [pure_ok] at h

/-- The names `lift` may make next. -/
def window (at' : Int) : Nat → List Text
  | 0 => []
  | left + 1 => nm (at' + 1) :: window (at' + 1) left

theorem liftedName_ok (k : Int) (r : Text) (h : «claims».«liftedName» k = some (.ok r)) : r = nm k := by
  unfold «claims».«liftedName» at h
  rw [pure_ok] at h
  exact h.symm

theorem nextNames_ok (left : Nat) (at' : Int) (done r : List Text)
    (h : «claims».«nextNames» at' left done = some (.ok r)) : r = done ++ window at' left := by
  induction left generalizing at' done with
  | zero =>
    have none' : ((0 : Nat) : Int) ≤ 0 := by omega
    rw [«claims».«nextNames»] at h
    simp only [none', decide_true, ite_true, pure_bind, pure_ok] at h
    subst h; simp [window]
  | succ k ih =>
    have some' : ¬ ((k + 1 : Nat) : Int) ≤ 0 := by omega
    rw [«claims».«nextNames»] at h
    simp only [some', decide_false, Bool.false_eq_true, ite_false, pure_bind] at h
    obtain ⟨a, ha, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ ha
    obtain ⟨l, hl, h⟩ := (bind_ok _ _ _).mp h
    have : l = (k : Int) := by
      unfold Trellis.sub at hl
      have := ((checked_eq_ok _ _).mp hl).2
      omega
    subst this
    obtain ⟨a2, ha2, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ ha2
    obtain ⟨name, hname, h⟩ := (bind_ok _ _ _).mp h
    have := liftedName_ok _ _ hname
    subst this
    rw [ih _ _ h]
    simp [window]

theorem window_mem (left : Nat) (at' k : Int) (low : at' < k) (high : k ≤ at' + left) :
    nm k ∈ window at' left := by
  induction left generalizing at' with
  | zero => omega
  | succ n ih =>
    rw [window]
    by_cases first : k = at' + 1
    · rw [first]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (at' + 1) (by omega) (by omega))

theorem window_apart (left : Nat) (at' : Int) (once : (window at' left).Nodup) (i j : Int)
    (il : at' < i) (ih' : i ≤ at' + left) (jl : at' < j) (jh : j ≤ at' + left) (same : nm i = nm j) : i = j := by
  induction left generalizing at' with
  | zero => omega
  | succ n ih =>
    rw [window, List.nodup_cons] at once
    by_cases fi : i = at' + 1
    · by_cases fj : j = at' + 1
      · omega
      · exfalso
        apply once.1
        rw [← fi, same]
        exact window_mem _ _ _ (by omega) (by omega)
    · by_cases fj : j = at' + 1
      · exfalso
        apply once.1
        rw [← fj, ← same]
        exact window_mem _ _ _ (by omega) (by omega)
      · exact ih (at' + 1) once.2 (by omega) (by omega) (by omega) (by omega)

theorem unused_ok (list : List Text) (left : Nat) (at' : Int)
    (h : «claims».«unused» list at' left = some (.ok true)) :
    ∀ k, at' < k → k ≤ at' + left → nm k ∉ list := by
  induction left generalizing at' with
  | zero => intro k low high; omega
  | succ n ih =>
    have some' : ¬ ((n + 1 : Nat) : Int) ≤ 0 := by omega
    rw [«claims».«unused»] at h
    simp only [some', decide_false, Bool.false_eq_true, ite_false, pure_bind] at h
    obtain ⟨a, ha, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ ha
    obtain ⟨name, hname, h⟩ := (bind_ok _ _ _).mp h
    have := liftedName_ok _ _ hname
    subst this
    obtain ⟨found, hfound, h⟩ := (bind_ok _ _ _).mp h
    cases found with
    | true => simp [pure_ok] at h
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨a2, ha2, h⟩ := (bind_ok _ _ _).mp h
      cases add_ok _ _ _ ha2
      obtain ⟨l, hl, h⟩ := (bind_ok _ _ _).mp h
      have : l = (n : Int) := by
        unfold Trellis.sub at hl
        have := ((checked_eq_ok _ _).mp hl).2
        omega
      subst this
      intro k low high
      by_cases first : k = at' + 1
      · subst first
        simpa using has_ok _ _ 0 (by omega) hfound
      · exact ih (at' + 1) h k (by omega) (by omega)

theorem isNext_ok (name : Text) (left : Nat) (at' : Int)
    (h : «claims».«isNext» name at' left = some (.ok false)) :
    ∀ k, at' < k → k ≤ at' + left → name ≠ nm k := by
  induction left generalizing at' with
  | zero => intro k low high; omega
  | succ n ih =>
    have some' : ¬ ((n + 1 : Nat) : Int) ≤ 0 := by omega
    rw [«claims».«isNext»] at h
    simp only [some', decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨a, ha, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ ha
    obtain ⟨first', hname, h⟩ := (bind_ok _ _ _).mp h
    have := liftedName_ok _ _ hname
    subst this
    cases e : name == nm (at' + 1)
    · simp only [e, Bool.false_eq_true, ite_false, bind_pure] at h
      obtain ⟨a2, ha2, h⟩ := (bind_ok _ _ _).mp h
      cases add_ok _ _ _ ha2
      obtain ⟨l, hl, h⟩ := (bind_ok _ _ _).mp h
      have : l = (n : Int) := by
        unfold Trellis.sub at hl
        have := ((checked_eq_ok _ _).mp hl).2
        omega
      subst this
      intro k low high
      by_cases first : k = at' + 1
      · subst first
        intro same
        rw [same] at e
        simp at e
      · exact ih (at' + 1) h k (by omega) (by omega)
    · simp [e, pure_ok] at h

theorem boundBy_ok (e : TE) (list r : List Text) (h : «claims».«boundBy» e list = some (.ok r)) :
    r = list ++ bnd e := by
  induction size : sizeOf e using Nat.strongRecOn generalizing e list r with
  | _ n ih =>
    have args_ok : ∀ (args : List TE) (list r : List Text), (∀ a ∈ args, sizeOf a < n) →
        Trellis.fold (m := M) args list (fun found_ arg_ => do pure (← «claims».«boundBy» arg_ found_)) = some (.ok r) →
        r = list ++ bndL args := by
      intro args
      induction args with
      | nil =>
        intro list r _ h
        unfold Trellis.fold at h
        rw [List.foldlM_nil, pure_ok] at h
        simp [bndL, ← h]
      | cons a rest ihr =>
        intro list r small h
        unfold Trellis.fold at h
        rw [List.foldlM_cons] at h
        obtain ⟨one, hone, h⟩ := (bind_ok _ _ _).mp h
        try rw [bind_pure] at hone
        have := ih _ (small a (by simp)) a list one hone rfl
        subst this
        rw [ihr _ r (fun a mem => small a (List.mem_cons_of_mem _ mem)) h]
        simp [bndL]
    obtain ⟨line, kind, coercion, node⟩ := e
    rw [«claims».«boundBy».eq_def] at h
    try dsimp only at h
    try simp only [bind_pure, pure_bind] at h
    cases node with
    | TBuiltin name args about =>
      exact args_ok args _ _ (fun a mem => by
        have := List.sizeOf_lt_of_mem mem; simp at size; omega) (by simpa using h)
    | TDirect id types args passed effects =>
      exact args_ok args _ _ (fun a mem => by
        have := List.sizeOf_lt_of_mem mem; simp at size; omega) (by simpa using h)
    | TNegate x =>
      exact ih _ (by simp at size; omega) x _ _ h rfl
    | TBinary op l rr about =>
      dsimp only at h
      obtain ⟨one, hone, h⟩ := (bind_ok _ _ _).mp h
      have := ih _ (by simp at size; omega) l _ _ hone rfl
      subst this
      rw [ih _ (by simp at size; omega) rr _ _ h rfl]
      simp [bnd, bndN]
    | TLetIn bs result =>
      dsimp only at h
      obtain ⟨one, hone, h⟩ := (bind_ok _ _ _).mp h
      have small : ∀ name value, (.«TFieldValue» name value : FV) ∈ bs → sizeOf value < n := by
        intro name value mem
        have := List.sizeOf_lt_of_mem mem
        simp at this size; omega
      have binds : ∀ (bs : List FV) (list r : List Text),
          (∀ name value, (.«TFieldValue» name value : FV) ∈ bs → sizeOf value < n) →
          Trellis.fold (m := M) bs list (fun found_ one_ => do pure (← «claims».«boundByBinding» one_ found_))
            = some (.ok r) → r = list ++ bndB bs := by
        intro bs
        induction bs with
        | nil =>
          intro list r _ h
          unfold Trellis.fold at h
          rw [List.foldlM_nil, pure_ok] at h
          simp [bndB, ← h]
        | cons b rest ihb =>
          intro list r small h
          obtain ⟨name, value⟩ := b
          unfold Trellis.fold at h
          rw [List.foldlM_cons] at h
          obtain ⟨one, hone, h⟩ := (bind_ok _ _ _).mp h
          try rw [bind_pure] at hone
          rw [«claims».«boundByBinding».eq_def] at hone
          try dsimp only at hone
          try simp only [bind_pure, pure_bind] at hone
          obtain ⟨inner, hinner, hone⟩ := (bind_ok _ _ _).mp hone
          have := ih _ (small name value (by simp)) value _ _ hinner rfl
          subst this
          rw [pure_ok] at hone
          subst hone
          rw [ihb _ r (fun n v mem => small n v (List.mem_cons_of_mem _ mem)) h]
          simp [bndB, bndF]
      have := binds bs _ _ small hone
      subst this
      rw [ih _ (by simp at size; omega) result _ _ h rfl]
      simp [bnd, bndN]
    | _ =>
      simp only [pure_ok] at h
      simp [bnd, bndN, ← h]

theorem sameTexts_ok (l : List Text) (at' : Int) (b : Bool) (low : 0 ≤ at')
    (h : «claims».«sameTexts» l l at' = some (.ok b)) : b = true := by
  induction size : l.length - at'.toNat generalizing at' with
  | zero =>
    have high : at' ≥ Trellis.length l := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«sameTexts»] at h
    simp only [bne_self_eq_false, low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    exact h.symm
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length l := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«sameTexts»] at h
    simp only [bne_self_eq_false, low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨one, hone, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨two, htwo, h⟩ := (bind_ok _ _ _).mp h
    rw [hone] at htwo
    cases htwo
    simp only [beq_self_eq_true, ite_true, bind_pure] at h
    obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ hsum
    exact ih (at' + 1) (by omega) h (by omega)

theorem sameNamed_ok (l : List Named) (at' : Int) (b : Bool) (low : 0 ≤ at')
    (h : «claims».«sameNamed» l l at' = some (.ok b)) : b = true := by
  induction size : l.length - at'.toNat generalizing at' with
  | zero =>
    have high : at' ≥ Trellis.length l := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«sameNamed»] at h
    simp only [bne_self_eq_false, low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    exact h.symm
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length l := by rw [length_is]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«sameNamed»] at h
    simp only [bne_self_eq_false, low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨one, hone, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨two, htwo, h⟩ := (bind_ok _ _ _).mp h
    rw [hone] at htwo
    cases htwo
    simp only [beq_self_eq_true, ite_true, pure_bind, bind_pure] at h
    obtain ⟨c, hc, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨d, hd, h⟩ := (bind_ok _ _ _).mp h
    rw [hc] at hd
    cases hd
    try simp only [beq_self_eq_true, ite_true] at h
    obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ hsum
    exact ih (at' + 1) (by omega) h (by omega)

theorem run_handled {L α : Type} (init : L) (body : E (Unit × L) (Empty ⊕ Empty) α)
    (final : Empty → E (Unit × L) Empty α) (v : α)
    (h : run (handling (σ := Unit) (ε := Empty) (L := L) (A := Empty) init body final) = some (.ok v)) :
    ∃ t, body ((), init) = some (.ok v, t) := by
  rw [run_eq, handling_run] at h
  cases e : body ((), init) with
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

theorem Proof.«claims».«liftingKeepsValues».holds : Claim.«claims».«liftingKeepsValues».holds := by
  intro m args env start claim
  unfold «claims».«liftingKeepsValues» at claim
  by_cases negative : start < 0
  · simp [negative, pure_ok] at claim
  simp only [negative, decide_false, Bool.false_eq_true, ite_false, pure_bind] at claim
  obtain ⟨inner, hinner, k1⟩ := (bind_ok _ _ _).mp claim
  obtain ⟨copies, hcopies, k2⟩ := (bind_ok _ _ _).mp k1
  cases copies with
  | false => simp [pure_ok] at k2
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at k2
  obtain ⟨once, honce, k3⟩ := (bind_ok _ _ _).mp k2
  cases once with
  | false => simp [pure_ok] at k3
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at k3
  obtain ⟨free, hfree, k4⟩ := (bind_ok _ _ _).mp k3
  cases free with
  | false => simp [pure_ok] at k4
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at k4
  obtain ⟨nexts, hnexts, k5⟩ := (bind_ok _ _ _).mp k4
  obtain ⟨alike, halike, k6⟩ := (bind_ok _ _ _).mp k5
  cases alike with
  | false => simp [pure_ok] at k6
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at k6
  obtain ⟨clear, hclear, k7⟩ := (bind_ok _ _ _).mp k6
  cases clear with
  | false => simp [pure_ok] at k7
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at k7
  obtain ⟨before, hbefore, k8⟩ := (bind_ok _ _ _).mp k7
  cases before with
  | none => simp [pure_ok] at k8
  | some before =>
  simp only [pure_bind] at k8
  obtain ⟨envF, vsF⟩ := before
  -- what the checks say
  have inner_is : inner = bndL args := by
    have : ∀ (list r : List Text) (args : List TE),
        Trellis.fold (m := M) args list (fun names_ arg_ => do pure (← «claims».«boundBy» arg_ names_)) = some (.ok r) →
        r = list ++ bndL args := by
      intro list r args
      induction args generalizing list with
      | nil =>
        intro h
        unfold Trellis.fold at h
        rw [List.foldlM_nil, pure_ok] at h
        simp [bndL, ← h]
      | cons a rest ih =>
        intro h
        unfold Trellis.fold at h
        rw [List.foldlM_cons] at h
        obtain ⟨one, hone, h⟩ := (bind_ok _ _ _).mp h
        try rw [bind_pure] at hone
        have := boundBy_ok _ _ _ hone
        subst this
        rw [ih _ h]
        simp [bndL]
    simpa using this [] inner args hinner
  subst inner_is
  have good : ∀ x ∈ bndL args, isCopy x = true := by
    intro x mem
    have := all_ok _ _ hcopies x mem
    try simp only [bind_pure] at this
    rw [starts_hash] at this
    cases e : isCopy x
    · rw [e] at this; cases this
    · rfl
  have nodup : (bndL args).Nodup := by simpa using differ_ok _ 0 (by omega) honce
  have count : ((args.length : Nat) : Int) = Trellis.length args := rfl
  have unused : ∀ k, start < k → k ≤ start + args.length → nm k ∉ bndL args :=
    unused_ok _ args.length start hfree
  have nexts_is : nexts = window start args.length := by
    simpa using nextNames_ok args.length start [] nexts hnexts
  subst nexts_is
  have next_once : (window start args.length).Nodup := by simpa using differ_ok _ 0 (by omega) halike
  have env_fine : ∀ b ∈ env, b.«name» ∉ bndL args ∧ ∀ k, start < k → k ≤ start + args.length → b.«name» ≠ nm k := by
    intro b mem
    have h := all_ok _ _ hclear b mem
    try simp only [bind_pure] at h
    obtain ⟨there, hthere, h⟩ := (bind_ok _ _ _).mp h
    cases there with
    | true => simp [pure_ok] at h
    | false =>
      simp only [Bool.not_false, ite_true] at h
      obtain ⟨next, hnext, h⟩ := (bind_ok _ _ _).mp h
      cases next with
      | true => simp [pure_ok] at h
      | false =>
        exact ⟨by simpa using has_ok _ _ 0 (by omega) hthere, isNext_ok _ args.length start hnext⟩
  have env_names : ∀ x ∈ names env, x ∉ bndL args ∧ ∀ k, start < k → k ≤ start + args.length → x ≠ nm k := by
    intro x mem
    obtain ⟨b, bmem, rfl⟩ := List.mem_map.mp mem
    exact env_fine b bmem
  have values := valuesOf_vals _ _ _ 0 _ _ (by omega) hbefore
  simp only [Int.toNat_zero, List.drop_zero] at values
  -- what `lift` gives
  obtain ⟨t, body⟩ := run_handled _ _ _ _ k8
  obtain ⟨lifted, u, hfold, body⟩ := then_ok body
  have start_inv : Lifts m env [] [] [] [] [] := by
    refine ⟨fun r h => ?_, fun env2 _ r h => ?_, by simp, by simp [names]⟩
    · simp only [bnds, pure_ok] at h
      simp [← h]
    · simp only [vals, pure_ok] at h
      simp [← h]
  have fold_is : (List.foldlM (m := E (Unit × (Int × Unit)) (Empty ⊕ Empty))
      (fun done_ arg_ => «inline».«lift»
        { «next» := (fun _ => do
            let v := (← Trellis.add (← read (fun l => l.1)) (1 : Int))
            write (fun l => (v, l.2))
            return (← read (fun l => l.1))) } done_ arg_) (⟨[], [], true⟩ : Done) args) ((), (start, ()))
      = some (.ok lifted, u) := by
    unfold Trellis.fold at hfold
    simpa only [bind_pure] using hfold
  have next_ok : ∀ (s : Unit × (Int × Unit)) (n : Int) (s1 : Unit × (Int × Unit)),
      ((do
        let v := (← Trellis.add (← read (fun l => l.1)) (1 : Int))
        write (fun l => (v, l.2))
        return (← read (fun l => l.1))) : E (Unit × (Int × Unit)) (Empty ⊕ Empty) Int) s = some (.ok n, s1) →
      n = s.2.1 + 1 ∧ s1.2.1 = n := by
    intro s n s1 h
    obtain ⟨a, b⟩ := s
    obtain ⟨old, u1, hread, h⟩ := then_ok h
    rw [read_run] at hread
    cases hread
    obtain ⟨sum, u2, hsum, h⟩ := then_ok h
    have s2 := lift_state hsum
    have v := add_ok _ _ _ (lifted_ok hsum)
    rw [s2] at h
    obtain ⟨_, u3, hwrite, h⟩ := then_ok h
    rw [write_run] at hwrite
    cases hwrite
    obtain ⟨new, u4, hread, h⟩ := then_ok h
    cases hread
    cases h
    exact ⟨v, rfl⟩
  obtain ⟨B, more, inv, envis, nonhash⟩ := lift_all _ (fun s => s.2.1) next_ok m env args good nodup
    [] [] true [] vsF [] [] envF ((), (start, ())) lifted u start_inv (fun _ => rfl) (by simp)
    (by simpa using values)
    (fun x mem => ⟨fun c => (env_names x c).1 mem, by simp [names]⟩)
    (fun k low high => ⟨fun c => (env_names _ c).2 k low high rfl, by simp [names], unused k low high⟩)
    (fun i j il ih jl jh same => window_apart _ _ next_once i j il ih jl jh same)
    fold_is
  -- the bindings, then the arguments
  obtain ⟨named, u5, hbind, body⟩ := then_ok body
  have s5 := lift_state hbind
  have b1 := bind_bnds _ _ _ 0 _ (by omega) (lifted_ok hbind)
  simp only [Int.toNat_zero, List.drop_zero] at b1
  have named_is := inv.1 _ b1
  subst named_is
  dsimp only at body
  obtain ⟨after, u6, hvals, body⟩ := then_ok body
  have v2 := valuesOf_vals _ _ _ 0 _ _ (by omega) (lifted_ok hvals)
  simp only [Int.toNat_zero, List.drop_zero] at v2
  have after_is := inv.2.1 _ (agree_refl _) _ v2
  subst after_is
  dsimp only at body
  obtain ⟨texts, u7, htexts, body⟩ := then_ok body
  have texts_true := sameTexts_ok _ 0 _ (by omega) (lifted_ok htexts)
  subst texts_true
  simp only [ite_true] at body
  obtain ⟨one, u8, hone, body⟩ := then_ok body
  obtain ⟨two, u9, htwo, body⟩ := then_ok body
  have is1 := source_ok _ 0 _ _ (by omega) (lifted_ok hone)
  have is2 := source_ok _ 0 _ _ (by omega) (lifted_ok htwo)
  simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at is1 is2
  have : two = one := by
    rw [is1, is2, envis, src_append, src_append, src_append, src_copies B inv.2.2.1, List.append_nil]
  subst this
  obtain ⟨last, u10, hlast, body⟩ := then_ok body
  have last_true := sameNamed_ok _ 0 _ (by omega) (lifted_ok hlast)
  subst last_true
  cases body
