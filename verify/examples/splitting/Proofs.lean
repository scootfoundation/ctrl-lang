import Model
set_option linter.unusedSimpArgs false
open Trellis

abbrev TE := «typed».«TExpr»
abbrev Written := «typed».«TFieldValue»
abbrev Field := «shapes».«Field»
abbrev Named := «record name value» Text Text

def writtenName : Written → Text | .«TFieldValue» name _ => name
def writtenValue : Written → TE | .«TFieldValue» _ value => value
def fieldName : Field → Text | .«Field» name _ => name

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

/-- What a name stands for: what it was last bound to. -/
def look (env : List Named) (wanted : Text) : Option Text :=
  (env.reverse.find? (fun b => b.«name» == wanted)).map (·.«value»)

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
    simp only [low, high', decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_ok] at h
    obtain ⟨here, hhere, h⟩ := h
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
    · simp only [e, Bool.false_eq_true, ite_false, bind_ok] at h
      obtain ⟨before, hbefore, h⟩ := h
      have := add_ok
      have step : before = at' - 1 := by
        unfold Trellis.sub at hbefore
        exact ((checked_eq_ok _ _).mp hbefore).2.symm
      subst step
      have := ih (at' - 1) (by omega) h (by omega)
      simpa [look] using this
    · simp only [e, ite_true, bind_ok, pure_ok] at h
      obtain ⟨again, hagain, h⟩ := h
      rw [hhere] at hagain
      cases hagain
      subst h; rfl

theorem lookUp_all (env : List Named) (wanted : Text) (at' : Int) (r : Option Text)
    (last : Trellis.sub (Trellis.length env) 1 = some (.ok at'))
    (h : «claims».«lookUp» env wanted at' = some (.ok r)) : r = look env wanted := by
  have place : at' = Trellis.length env - 1 := by
    unfold Trellis.sub at last
    exact ((checked_eq_ok _ _).mp last).2.symm
  have len : Trellis.length env = (env.length : Int) := rfl
  rw [lookUp_ok env wanted at' r (by omega) h, List.take_of_length_le (by omega)]

/-- An expression that only reads a name. -/
def reads (name : Text) : TE → Prop
  | .«TExpr» _ _ none (.«TLocal» other) => other = name
  | _ => False

theorem valueOf_reads (e : TE) (name : Text) (env : List Named) (r : Option Text) (is : reads name e)
    (h : «claims».«valueOf» e env = some (.ok r)) : r = look env name := by
  obtain ⟨line, kind, coercion, node⟩ := e
  cases coercion with
  | some _ => cases is
  | none =>
    cases node <;> try (cases is; done)
    rename_i other
    have : other = name := is
    subst this
    simp only [«claims».«valueOf», pure_bind, bind_pure, bind_ok] at h
    obtain ⟨last, hlast, h⟩ := h
    exact lookUp_all env _ _ _ hlast h

/-! What `split` does with the record. -/

abbrev Records := Map Text (List Field)
abbrev Plan := «record aliases id params records worker» (Map Text Text) Text (List Text) Records Text

def thePlan (records : Records) : Plan := ⟨Map.empty, text "", [], records, text ""⟩

theorem meant_plain (records : Records) (name : Text) : «split».«meant» (thePlan records) name = pure name := by
  simp [«split».«meant», thePlan, Map.get_empty]

theorem inExpr_local {σ ε : Type} (S : «split».«Splitting».Ops σ ε) (T : «types».«Types».Ops σ ε)
    (records : Records) (line : Int) (kind : «shapes».«Type») (name : Text) (free : records.get name = none) :
    «split».«inExpr» S T (thePlan records) («typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» name)) false false
      = pure («typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» name)) := by
  rw [«split».«inExpr»]
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  rw [«split».«inNode».eq_def]
  have : (thePlan records).records = records := rfl
  have lifted : (liftM (pure name : M Text) : E σ ε Text) = pure name := by funext s; rfl
  simp [meant_plain, this, free, lifted]

/-- The name a part of the record is bound to. -/
def part (number : Int) (field : Text) : Text := ((text "#s" ++ ofInt number) ++ text ".") ++ field

def bound (number : Int) (w : Written) : Written := .«TFieldValue» (part number (writtenName w)) (writtenValue w)

/-- A value written as a name, which is not a record held in parts. -/
def plain (records : Records) (w : Written) : Prop :=
  ∃ line kind name, writtenValue w = «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» name)
    ∧ records.get name = none

theorem held_ok {σ ε : Type} (S : «split».«Splitting».Ops σ ε) (T : «types».«Types».Ops σ ε)
    (records : Records) (values : List Written) (number at' : Int) (done chosen : List Written) (s t : σ)
    (all : ∀ w ∈ values, plain records w) (low : 0 ≤ at')
    (h : «split».«held» S T (thePlan records) values number at' done s = some (.ok chosen, t)) :
    chosen = done ++ (values.drop at'.toNat).map (bound number) := by
  induction size : values.length - at'.toNat generalizing at' done s with
  | zero =>
    have high : at' ≥ Trellis.length values := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«held»] at h
    simp only [high, decide_true, ite_true, pure_bind, pure_run] at h
    cases h
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length values := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«held»] at h
    simp only [high, decide_false, Bool.false_eq_true, ite_false, pure_bind] at h
    obtain ⟨here, u, hhere, h⟩ := then_ok h
    have got := (index_ok _ _ _ (lifted_ok hhere)).2
    have mem : here ∈ values := List.mem_of_getElem? got
    obtain ⟨line, kind, name, is, free⟩ := all here mem
    obtain ⟨field, value⟩ := here
    have : value = _ := is
    subst this
    simp only [inExpr_local S T records line kind name free, pure_bind] at h
    obtain ⟨sum, v, hsum, h⟩ := then_ok h
    have sum_is := add_ok _ _ _ (lifted_ok hsum)
    subst sum_is
    have := ih (at' + 1) _ _ (by omega) h (by omega)
    rw [this, drop_of_get _ _ _ got]
    have : (at' + 1).toNat = at'.toNat + 1 := by omega
    simp [this, bound, part, writtenName, writtenValue]

theorem isGiven_ok (chosen : List Written) (name : Text) (at' : Int) (b : Bool) (low : 0 ≤ at')
    (h : «split».«isGiven» chosen name at' = some (.ok b)) :
    b = (chosen.drop at'.toNat).any (fun w => writtenName w == name) := by
  induction size : chosen.length - at'.toNat generalizing at' with
  | zero =>
    have high : at' ≥ Trellis.length chosen := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«isGiven»] at h
    simp only [high, decide_true, ite_true, pure_bind, pure_ok, bind_pure] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length chosen := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«isGiven»] at h
    simp only [high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure, bind_ok] at h
    obtain ⟨here, hhere, h⟩ := h
    have got := (index_ok _ _ _ hhere).2
    rw [drop_of_get _ _ _ got]
    obtain ⟨other, value⟩ := here
    simp only [List.any_cons, show writtenName (.«TFieldValue» other value) = other from rfl]
    cases e : other == name
    · simp only [e, Bool.false_eq_true, ite_false, bind_pure, bind_ok] at h
      obtain ⟨sum, hsum, h⟩ := h
      have := add_ok _ _ _ hsum
      subst this
      have next : (at' + 1).toNat = at'.toNat + 1 := by omega
      have := ih (at' + 1) (by omega) h (by omega)
      rw [next] at this
      simpa using this
    · simp only [e, ite_true, pure_ok] at h
      simp [← h]

/-- What `picked` gives for one field. -/
def PartIs (chosen : List Written) (number line : Int) (base : List TE) (i : Nat) (f : Field) (value : TE) : Prop :=
  match f with
  | .«Field» field kind =>
    if chosen.any (fun w => writtenName w == part number field) then
      value = «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» (part number field))
    else base[i]? = some value

theorem picked_ok (fields : List Field) (chosen : List Written) (number line : Int) (base : List TE)
    (at' : Int) (done values : List TE) (low : 0 ≤ at')
    (h : «split».«picked» fields chosen number line base at' done = some (.ok values)) :
    ∃ rest, values = done ++ rest ∧ rest.length = fields.length - at'.toNat ∧
      ∀ i f, fields[at'.toNat + i]? = some f →
        ∃ v, rest[i]? = some v ∧ PartIs chosen number line base (at'.toNat + i) f v := by
  induction size : fields.length - at'.toNat generalizing at' done with
  | zero =>
    have high : at' ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«picked»] at h
    simp only [high, decide_true, ite_true, pure_bind, pure_ok] at h
    subst h
    refine ⟨[], by simp, rfl, fun i f got => ?_⟩
    obtain ⟨small, _⟩ := List.getElem?_eq_some_iff.mp got
    omega
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«picked»] at h
    simp only [high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_ok] at h
    obtain ⟨here, hhere, h⟩ := h
    have got := (index_ok _ _ _ hhere).2
    obtain ⟨field, kind⟩ := here
    simp only [pure_bind, bind_ok] at h
    obtain ⟨is, his, h⟩ := h
    have hany := isGiven_ok _ _ _ _ (by omega) his
    have step : ∃ value, «split».«picked» fields chosen number line base (at' + 1) (done ++ [value]) = some (.ok values)
        ∧ ((is = true ∧ value = «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» (part number field)))
          ∨ (is = false ∧ base[at'.toNat]? = some value)) := by
      by_cases e : is = true
      · simp only [e, ite_true, bind_ok] at h
        obtain ⟨sum, hsum, h⟩ := h
        cases add_ok _ _ _ hsum
        exact ⟨_, h, Or.inl ⟨e, rfl⟩⟩
      · simp only [e, Bool.false_eq_true, ite_false, bind_ok] at h
        obtain ⟨value, hvalue, sum, hsum, h⟩ := h
        cases add_ok _ _ _ hsum
        exact ⟨value, h, Or.inr ⟨by simpa using e, (index_ok _ _ _ hvalue).2⟩⟩
    obtain ⟨value, h, how⟩ := step
    have next : (at' + 1).toNat = at'.toNat + 1 := by omega
    obtain ⟨rest, same, len, each⟩ := ih (at' + 1) _ (by omega) h (by omega)
    refine ⟨value :: rest, by simp [same], by simp [len], fun i f gotf => ?_⟩
    cases i with
    | zero =>
      rw [Nat.add_zero, got] at gotf
      cases gotf
      refine ⟨value, rfl, ?_⟩
      simp only [Int.toNat_zero, List.drop_zero] at hany
      have same_any : chosen.any (fun w => writtenName w == part number field) = is := hany.symm
      unfold PartIs
      simp only [same_any]
      rcases how with ⟨e, same⟩ | ⟨e, same⟩
      · simp only [e, ite_true]; exact same
      · simp only [e, Bool.false_eq_true, ite_false]; exact same
    | succ i =>
      have place : at'.toNat + (i + 1) = (at' + 1).toNat + i := by omega
      rw [place] at gotf ⊢
      simpa using each i f gotf

/-! What the claim's functions give. -/

def source (w : Written) : Text :=
  match writtenValue w with
  | .«TExpr» _ _ _ (.«TLocal» name) => name
  | _ => []

theorem isHeld_ok (w : Written) (base : Option Text) (env : List Named)
    (h : «claims».«isHeld» w base env = some (.ok true)) :
    (∃ line kind, writtenValue w = «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» (source w)))
      ∧ (∃ v, look env (source w) = some v) ∧ base ≠ some (source w) := by
  obtain ⟨field, ⟨line, kind, coercion, node⟩⟩ := w
  unfold «claims».«isHeld» at h
  cases coercion with
  | some _ => simp [pure_ok] at h
  | none =>
    cases node <;> try (simp [pure_ok] at h; done)
    rename_i name
    simp only [pure_bind, bind_pure, bind_ok] at h
    obtain ⟨last, hlast, found, hfound, h⟩ := h
    have look_is := lookUp_all _ _ _ _ hlast hfound
    cases found with
    | none => simp [pure_ok] at h
    | some v =>
      refine ⟨⟨line, kind, rfl⟩, ⟨v, look_is.symm⟩, ?_⟩
      change base ≠ some name
      cases base with
      | none => nofun
      | some other =>
        simp only [pure_ok, pure_bind] at h
        intro same
        cases same
        simp at h

theorem comesAgain_ok (names : List Text) (name : Text) (at' : Int) (low : 0 ≤ at')
    (h : «claims».«comesAgain» names name at' = some (.ok false)) : name ∉ names.drop at'.toNat := by
  induction size : names.length - at'.toNat generalizing at' with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length names := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«comesAgain»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure, bind_ok] at h
    obtain ⟨here, hhere, h⟩ := h
    have got := (index_ok _ _ _ hhere).2
    rw [drop_of_get _ _ _ got]
    cases e : here == name
    · simp only [e, Bool.false_eq_true, ite_false, bind_pure, bind_ok] at h
      obtain ⟨sum, hsum, h⟩ := h
      cases add_ok _ _ _ hsum
      have next : (at' + 1).toNat = at'.toNat + 1 := by omega
      have := ih (at' + 1) (by omega) h (by omega)
      rw [next] at this
      have differ : name ≠ here := fun same => by simp [same] at e
      simp [differ, this]
    · simp [e, pure_ok] at h

theorem differ_ok (names : List Text) (at' : Int) (low : 0 ≤ at')
    (h : «claims».«differ» names at' = some (.ok true)) : (names.drop at'.toNat).Nodup := by
  induction size : names.length - at'.toNat generalizing at' with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length names := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«differ»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure, bind_ok] at h
    obtain ⟨here, hhere, sum, hsum, again, hagain, h⟩ := h
    have got := (index_ok _ _ _ hhere).2
    rw [drop_of_get _ _ _ got]
    cases add_ok _ _ _ hsum
    cases again
    · simp only [Bool.false_eq_true, ite_false, bind_ok] at h
      obtain ⟨sum, hsum, h⟩ := h
      cases add_ok _ _ _ hsum
      have next : (at' + 1).toNat = at'.toNat + 1 := by omega
      have rest := ih (at' + 1) (by omega) h (by omega)
      have fresh := comesAgain_ok _ _ _ (by omega) hagain
      rw [next] at rest fresh
      exact List.nodup_cons.mpr ⟨fresh, rest⟩
    · simp [pure_ok] at h

theorem writtenFor_ok (written : List Written) (field : Text) (at' : Int) (r : Option TE) (low : 0 ≤ at')
    (h : «claims».«writtenFor» written field at' = some (.ok r)) :
    r = ((written.drop at'.toNat).find? (fun w => writtenName w == field)).map writtenValue := by
  induction size : written.length - at'.toNat generalizing at' with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)]
    have high : at' ≥ Trellis.length written := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«writtenFor»] at h
    have low' : ¬ at' < 0 := by omega
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    cases h
    rfl
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length written := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«writtenFor»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure, bind_ok] at h
    obtain ⟨here, hhere, h⟩ := h
    have got := (index_ok _ _ _ hhere).2
    rw [drop_of_get _ _ _ got]
    obtain ⟨other, value⟩ := here
    simp only [List.find?_cons, show writtenName (.«TFieldValue» other value) = other from rfl]
    cases e : other == field
    · simp only [e, Bool.false_eq_true, ite_false, bind_pure, bind_ok] at h
      obtain ⟨sum, hsum, h⟩ := h
      cases add_ok _ _ _ hsum
      have next : (at' + 1).toNat = at'.toNat + 1 := by omega
      have := ih (at' + 1) (by omega) h (by omega)
      rwa [next] at this
    · simp only [e, ite_true, pure_bind, pure_ok] at h
      cases h
      rfl

theorem nameOf_is (f : Field) : «claims».«nameOf» f = pure (fieldName f) := by
  cases f; simp [«claims».«nameOf», fieldName]

/-- The value a field should have. -/
def Wants (written : List Written) (base : Option Text) (env : List Named) (f : Field) (v : Text) : Prop :=
  match written.find? (fun w => writtenName w == fieldName f) with
  | some w => «claims».«valueOf» (writtenValue w) env = some (.ok (some v))
  | none => ∃ b, base = some b ∧ look env ((b ++ text ".") ++ fieldName f) = some v

theorem expected_ok (fields : List Field) (written : List Written) (base : Option Text) (env : List Named)
    (at' : Int) (wanted : List Text) (low : 0 ≤ at')
    (h : «claims».«expected» fields written base env at' = some (.ok (some wanted))) :
    wanted.length = fields.length - at'.toNat ∧
      ∀ i f, fields[at'.toNat + i]? = some f → ∃ v, wanted[i]? = some v ∧ Wants written base env f v := by
  induction size : fields.length - at'.toNat generalizing at' wanted with
  | zero =>
    have high : at' ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«expected».eq_def] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    cases h
    refine ⟨rfl, fun i f got => ?_⟩
    obtain ⟨small, _⟩ := List.getElem?_eq_some_iff.mp got
    omega
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«expected».eq_def] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure, bind_ok] at h
    obtain ⟨field, hfield, name, hname, found, hfound, value, hvalue, h⟩ := h
    have got := (index_ok _ _ _ hfield).2
    rw [nameOf_is, pure_ok] at hname
    subst hname
    have found_is := writtenFor_ok _ _ _ _ (by omega) hfound
    simp only [Int.toNat_zero, List.drop_zero] at found_is
    cases value with
    | none => simp [pure_ok] at h
    | some v =>
      simp only [bind_ok] at h
      obtain ⟨sum, hsum, rest, hrest, h⟩ := h
      cases add_ok _ _ _ hsum
      cases rest with
      | none => simp [pure_ok] at h
      | some rest =>
        simp only [pure_ok] at h
        cases h
        have next : (at' + 1).toNat = at'.toNat + 1 := by omega
        obtain ⟨len, each⟩ := ih (at' + 1) _ (by omega) hrest (by omega)
        refine ⟨by simp [len], fun i f gotf => ?_⟩
        cases i with
        | zero =>
          rw [Nat.add_zero, got] at gotf
          cases gotf
          refine ⟨v, rfl, ?_⟩
          unfold Wants
          cases e : written.find? (fun w => writtenName w == fieldName field) with
          | some w =>
            rw [e] at found_is
            subst found_is
            exact hvalue
          | none =>
            rw [e] at found_is
            subst found_is
            simp only [Option.map_none] at hvalue
            cases base with
            | none => simp [pure_ok] at hvalue
            | some b =>
              simp only [bind_ok] at hvalue
              obtain ⟨again, hagain, name, hname, last, hlast, hvalue⟩ := hvalue
              rw [hfield] at hagain
              cases hagain
              rw [nameOf_is, pure_ok] at hname
              subst hname
              exact ⟨b, rfl, (lookUp_all _ _ _ _ hlast hvalue).symm⟩
        | succ i =>
          have place : at'.toNat + (i + 1) = (at' + 1).toNat + i := by omega
          rw [place] at gotf
          simpa using each i f gotf

theorem each_ok (values : List TE) (wanted : List Text) (env : List Named) (at' : Int) (b : Bool) (low : 0 ≤ at')
    (same : values.length = wanted.length)
    (right : ∀ (i : Nat) (e : TE), values[i]? = some e → ∃ w, wanted[i]? = some w ∧
      ∀ r, «claims».«valueOf» e env = some (.ok r) → r = some w)
    (h : «claims».«each» values wanted env at' = some (.ok b)) : b = true := by
  induction size : values.length - at'.toNat generalizing at' with
  | zero =>
    have high : at' ≥ Trellis.length values := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«each»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    exact h.symm
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length values := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have high' : ¬ at' ≥ Trellis.length wanted := by
      unfold Trellis.length at high ⊢; rwa [← same]
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«each»] at h
    simp only [low', high, high', decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure, bind_ok] at h
    obtain ⟨e, he, found, hfound, h⟩ := h
    have got := (index_ok _ _ _ he).2
    obtain ⟨w, gotw, gives⟩ := right _ _ got
    cases gives _ hfound
    simp only [bind_ok] at h
    obtain ⟨expected, hexpected, h⟩ := h
    have := (index_ok _ _ _ hexpected).2
    rw [gotw] at this
    cases this
    simp only [beq_self_eq_true, ite_true, bind_ok] at h
    obtain ⟨sum, hsum, h⟩ := h
    cases add_ok _ _ _ hsum
    exact ih (at' + 1) (by omega) h (by omega)

/-! Looking up past bindings of other names. -/

theorem look_past (env extra : List Named) (x : Text) (other : ∀ b ∈ extra, b.«name» ≠ x) :
    look (env ++ extra) x = look env x := by
  unfold look
  rw [List.reverse_append, List.find?_append]
  have : extra.reverse.find? (fun b => b.«name» == x) = none := by
    rw [List.find?_eq_none]
    intro b mem
    simpa using other b (List.mem_reverse.mp mem)
  rw [this, Option.none_or]

theorem look_held (env extra : List Named) (b : Named) (mem : b ∈ extra)
    (once : (extra.map (·.«name»)).Nodup) : look (env ++ extra) b.«name» = some b.«value» := by
  unfold look
  rw [List.reverse_append, List.find?_append]
  have : extra.reverse.find? (fun c => c.«name» == b.«name») = some b := by
    induction extra with
    | nil => cases mem
    | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at once
      rw [List.reverse_cons, List.find?_append]
      rcases List.mem_cons.mp mem with rfl | mem
      · have : rest.reverse.find? (fun c => c.«name» == b.«name») = none := by
          rw [List.find?_eq_none]
          intro c there same
          have same : c.«name» = b.«name» := by simpa using same
          exact once.1 (List.mem_map.mpr ⟨c, List.mem_reverse.mp there, same⟩)
        rw [this, Option.none_or]
        simp
      · rw [ih mem once.2]
        rfl
  rw [this]
  rfl

theorem starts (number : Int) (field : Text) :
    «standard/string».«startsWith» (part number field) (text "#") = pure true := by
  have hash : text "#" = [35] := by decide +kernel
  have hashed : text "#s" = [35, 115] := by decide +kernel
  unfold part
  rw [hash, hashed]
  generalize ofInt number = n
  generalize text "." = d
  unfold «standard/string».«startsWith»
  have long : Trellis.length ([35] : Text) ≤ Trellis.length ((([35, 115] : Text) ++ n ++ d) ++ field) := by
    unfold Trellis.length
    simp
    omega
  have one : Trellis.add 0 0 = some (.ok 0) := by rfl
  have two : Trellis.add 0 1 = some (.ok 1) := by rfl
  have first : Trellis.byteAt ((([35, 115] : Text) ++ n ++ d) ++ field) 0 = some (.ok 35) := by rfl
  have second : Trellis.byteAt ([35] : Text) 0 = some (.ok 35) := by rfl
  have matched : «standard/string».«matchesAt» ((([35, 115] : Text) ++ n ++ d) ++ field) [35] 0 0 = pure true := by
    rw [«standard/string».«matchesAt»]
    have no : ¬ ((0 : Int) == Trellis.length ([35] : Text)) = true := by decide
    simp only [no, ite_false, pure_bind, one, two, ok_bind, first, second]
    rw [«standard/string».«matchesAt»]
    have yes : ((1 : Int) == Trellis.length ([35] : Text)) = true := by decide
    simp [yes]
  simp only [long, decide_true, ite_true, matched, pure_bind, bind_pure]

theorem unheld (env : List Named) (b : Named) (mem : b ∈ env)
    (all : ∀ one ∈ env, «standard/string».«startsWith» one.«name» (text "#") = some (.ok false))
    (number : Int) (field : Text) : b.«name» ≠ part number field := by
  intro same
  have h := all b mem
  rw [same, starts] at h
  cases h

theorem fieldNames_ok (fields : List Field) (name : Text) (line at' : Int) (done values : List TE) (low : 0 ≤ at')
    (h : «split».«fieldNames» fields name line at' done = some (.ok values)) :
    values = done ++ (fields.drop at'.toNat).map (fun f => match f with
      | .«Field» field kind =>
        «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» ((name ++ text ".") ++ field))) := by
  induction size : fields.length - at'.toNat generalizing at' done with
  | zero =>
    have high : at' ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«fieldNames»] at h
    simp only [high, decide_true, ite_true, pure_bind, bind_pure, pure_ok] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«fieldNames»] at h
    simp only [high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure, bind_ok] at h
    obtain ⟨here, hhere, h⟩ := h
    have got := (index_ok _ _ _ hhere).2
    rw [drop_of_get _ _ _ got]
    obtain ⟨field, kind⟩ := here
    simp only [pure_bind, bind_ok] at h
    obtain ⟨sum, hsum, h⟩ := h
    cases add_ok _ _ _ hsum
    have next : (at' + 1).toNat = at'.toNat + 1 := by omega
    have := ih (at' + 1) _ (by omega) h (by omega)
    rw [next] at this
    simpa using this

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

theorem writtenName_is (w : Written) : «claims».«writtenName» w = pure (writtenName w) := by
  cases w; simp [«claims».«writtenName», writtenName]

theorem map_is {α β : Type} (f : α → M β) (g : α → β) (same : ∀ a, f a = pure (g a)) (list : List α) :
    Trellis.map (m := M) list f = pure (list.map g) := by
  have : f = fun a => pure (g a) := funext same
  subst this
  exact List.mapM_pure

theorem bindAll_ok (env : List Named) (bs : List Written) (names : Written → Text)
    (read : ∀ b ∈ bs, reads (names b) (writtenValue b))
    (held : ∀ b ∈ bs, ∃ v, look env (names b) = some v)
    (apart : ∀ b ∈ bs, ∀ c ∈ bs, writtenName c ≠ names b)
    (at' : Int) (done : List Named) (r : Option (List Named)) (low : 0 ≤ at')
    (old : ∀ d ∈ done, ∃ c ∈ bs, d.«name» = writtenName c)
    (h : «claims».«bindAll» bs (env ++ done) at' = some (.ok r)) :
    r = some ((env ++ done) ++ (bs.drop at'.toNat).map
      (fun b => ⟨writtenName b, (look env (names b)).getD []⟩)) := by
  induction size : bs.length - at'.toNat generalizing at' done with
  | zero =>
    have high : at' ≥ Trellis.length bs := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«bindAll»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length bs := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«bindAll»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure, bind_ok] at h
    obtain ⟨here, hhere, h⟩ := h
    have got := (index_ok _ _ _ hhere).2
    have mem : here ∈ bs := List.mem_of_getElem? got
    rw [drop_of_get _ _ _ got]
    have readsHere := read _ mem
    obtain ⟨v, heldHere⟩ := held _ mem
    have past : look (env ++ done) (names here) = some v := by
      rw [look_past, heldHere]
      intro d there
      obtain ⟨c, cmem, same⟩ := old d there
      rw [same]
      exact apart _ mem _ cmem
    have self : (look env (names here)).getD [] = v := by rw [heldHere]; rfl
    obtain ⟨name, value⟩ := here
    simp only [bind_ok] at h
    obtain ⟨found, hfound, h⟩ := h
    have := valueOf_reads _ _ _ _ readsHere hfound
    rw [past] at this
    subst this
    simp only [bind_ok] at h
    obtain ⟨sum, hsum, h⟩ := h
    cases add_ok _ _ _ hsum
    have next : (at' + 1).toNat = at'.toNat + 1 := by omega
    have := ih (at' + 1) (done ++ [⟨name, v⟩]) (by omega) ?_ (by rw [← List.append_assoc]; exact h) (by omega)
    · rw [this, next, List.map_cons, self]
      simp [writtenName]
    · intro d there
      rcases List.mem_append.mp there with there | there
      · exact old d there
      · rw [List.mem_singleton] at there
        subst there
        exact ⟨_, mem, rfl⟩

/-- Binding the parts and reading each value gives what each field should have. -/
theorem gives_ok (parts : «record bindings values» (List Written) (List TE)) (wanted : List Text)
    (env : List Named) (b : Bool) (names : Written → Text)
    (read : ∀ x ∈ parts.bindings, reads (names x) (writtenValue x))
    (held : ∀ x ∈ parts.bindings, ∃ v, look env (names x) = some v)
    (apart : ∀ x ∈ parts.bindings, ∀ y ∈ parts.bindings, writtenName y ≠ names x)
    (same : parts.values.length = wanted.length)
    (right : ∀ (i : Nat) (e : TE), parts.values[i]? = some e → ∃ w, wanted[i]? = some w ∧
      ∀ r, «claims».«valueOf» e (env ++ parts.bindings.map
        (fun x => ⟨writtenName x, (look env (names x)).getD []⟩)) = some (.ok r) → r = some w)
    (h : «claims».«gives» parts wanted env = some (.ok b)) : b = true := by
  unfold «claims».«gives» at h
  simp only [pure_bind, bind_pure, bind_ok] at h
  obtain ⟨after, hafter, h⟩ := h
  have := bindAll_ok env parts.bindings names read held apart 0 [] after (by omega)
    (by simp) (by simpa using hafter)
  simp only [List.append_nil, Int.toNat_zero, List.drop_zero] at this
  subst this
  have long : (Trellis.length parts.values == Trellis.length wanted) = true := by
    simp [Trellis.length, same]
  simp only [long, ite_true, bind_pure, pure_bind] at h
  exact each_ok _ _ _ 0 b (by omega) same right h

/-- A value of the field's type, with nothing to convert. -/
def typedAs (f : Field) (e : TE) : Prop :=
  match f with
  | .«Field» _ kind => ∃ line node, e = «typed».«TExpr».«TExpr» line kind none node

theorem keepsType_ok (e : TE) (f : Field) (r : Bool) (is : typedAs f e)
    (h : «claims».«keepsType» e f = some (.ok r)) : r = true := by
  obtain ⟨field, kind⟩ := f
  obtain ⟨line, node, rfl⟩ := is
  unfold «claims».«keepsType» at h
  simp only [pure_bind, bind_pure] at h
  cases kind with
  | TCon name arguments =>
    simp only [«claims».«isNamed», pure_bind, bind_pure] at h
    by_cases none' : Trellis.length arguments = 0
    · simp [none', pure_ok] at h
      exact h
    · simp [none', pure_ok] at h
      exact h
  | _ =>
    simp [«claims».«isVariable», «claims».«isParameter», pure_ok] at h
    exact h

theorem keepsTypes_ok (values : List TE) (fields : List Field)
    (right : ∀ (i : Nat) (e : TE) (f : Field), values[i]? = some e → fields[i]? = some f → typedAs f e)
    (at' : Int) (r : Bool) (low : 0 ≤ at')
    (h : «claims».«keepsTypes» values fields at' = some (.ok r)) : r = true := by
  induction size : values.length - at'.toNat generalizing at' with
  | zero =>
    have high : at' ≥ Trellis.length values := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«keepsTypes»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    exact h.symm
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length values := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«keepsTypes»] at h
    by_cases past : at' ≥ Trellis.length fields
    · simp only [low', high, past, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
      exact h.symm
    · simp only [low', high, past, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure, bind_ok] at h
      obtain ⟨e, he, f, hf, one, hone, h⟩ := h
      have := keepsType_ok _ _ _ (right _ _ _ (index_ok _ _ _ he).2 (index_ok _ _ _ hf).2) hone
      subst this
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_ok] at h
      obtain ⟨sum, hsum, h⟩ := h
      cases add_ok _ _ _ hsum
      exact ih (at' + 1) (by omega) h (by omega)

theorem matches_start (part' rest : Text) (done : Int) (r : Bool)
    (low : 0 ≤ done) (high : done ≤ Trellis.length part')
    (h : «standard/string».«matchesAt» (part' ++ rest) part' 0 done = some (.ok r)) : r = true := by
  induction size : part'.length - done.toNat generalizing done with
  | zero =>
    have at_end : (done == Trellis.length part') = true := by
      unfold Trellis.length at high ⊢; simp only [Int.ofNat_eq_natCast, beq_iff_eq] at high ⊢; omega
    rw [«standard/string».«matchesAt»] at h
    simp only [at_end, ite_true, pure_ok] at h
    exact h.symm
  | succ k ih =>
    have inside : done.toNat < part'.length := by omega
    have not_end : ¬ (done == Trellis.length part') = true := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast, beq_iff_eq]; omega
    rw [«standard/string».«matchesAt»] at h
    simp only [not_end, ite_false, pure_bind] at h
    obtain ⟨place, hplace, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨one, hone, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨other, hother, h⟩ := (bind_ok _ _ _).mp h
    have place_is : place = done := by
      have := add_ok _ _ _ hplace; omega
    subst place_is
    have same : Trellis.byteAt (part' ++ rest) place = Trellis.byteAt part' place := by
      have small : place < Trellis.length part' := by
        unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
      have small' : place < Trellis.length (part' ++ rest) := by
        unfold Trellis.length; simp only [Int.ofNat_eq_natCast, List.length_append]; omega
      have not_low : ¬ place < 0 := by omega
      unfold Trellis.byteAt Trellis.index
      simp [not_low, List.getElem?_append_left inside]
    rw [same, hother] at hone
    cases hone
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok] at h
    obtain ⟨sum, hsum, h⟩ := h
    cases add_ok _ _ _ hsum
    refine ih (place + 1) (by omega) ?_ h (by omega)
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega

theorem bindsNew_ok (bs : List Written) (start : Text)
    (all : ∀ b ∈ bs, ∃ rest, writtenName b = start ++ rest)
    (at' : Int) (r : Bool) (low : 0 ≤ at')
    (h : «claims».«bindsNew» bs start at' = some (.ok r)) : r = true := by
  induction size : bs.length - at'.toNat generalizing at' with
  | zero =>
    have high : at' ≥ Trellis.length bs := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«bindsNew»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    exact h.symm
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length bs := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«bindsNew»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure, bind_ok] at h
    obtain ⟨here, hhere, name, hname, starts', hstarts, h⟩ := h
    have mem := List.mem_of_getElem? (index_ok _ _ _ hhere).2
    obtain ⟨rest, is⟩ := all _ mem
    rw [writtenName_is, pure_ok] at hname
    subst hname
    rw [is] at hstarts
    have yes : starts' = true := by
      unfold «standard/string».«startsWith» at hstarts
      have long : Trellis.length start ≤ Trellis.length (start ++ rest) := by
        unfold Trellis.length; simp only [Int.ofNat_eq_natCast, List.length_append]; omega
      simp only [long, decide_true, ite_true, pure_bind, bind_pure] at hstarts
      exact matches_start _ _ 0 _ (by omega)
        (by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega) hstarts
    subst yes
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_ok] at h
    obtain ⟨sum, hsum, h⟩ := h
    cases add_ok _ _ _ hsum
    exact ih (at' + 1) (by omega) h (by omega)

theorem Proof.«claims».«splittingKeepsFields».holds : Claim.«claims».«splittingKeepsFields».holds := by
  intro fields written base line kind number env claim
  unfold «claims».«splittingKeepsFields» at claim
  simp only [bind_ok] at claim
  obtain ⟨everyHeld, hheld, claim⟩ := claim
  cases everyHeld with
  | false => simp [pure_ok] at claim
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_ok] at claim
  obtain ⟨names, hnames, once, honce, claim⟩ := claim
  rw [map_is _ _ writtenName_is, pure_ok] at hnames
  subst hnames
  cases once with
  | false => simp [pure_ok] at claim
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_ok] at claim
  obtain ⟨clean, hclean, claim⟩ := claim
  cases clean with
  | false => simp [pure_ok] at claim
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_ok] at claim
  obtain ⟨expected, hexpected, claim⟩ := claim
  cases expected with
  | none => simp [pure_ok] at claim
  | some wanted =>
  simp only [pure_bind, bind_ok] at claim
  obtain ⟨records, hrecords, spread, hspread, layout, hlayout, claim⟩ := claim
  have records_is : records = (match base with
      | some name => Map.empty.set name fields
      | none => Map.empty) := by
    cases base <;> simp only [pure_ok] at hrecords <;> exact hrecords.symm
  have spread_is : spread = base.map (fun name =>
      «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» name)) := by
    cases base <;> simp only [pure_ok] at hspread <;> exact hspread.symm
  have plan_is : (⟨Map.empty, text "", [], records, text ""⟩ : Plan) = thePlan records := rfl
  rw [plan_is] at claim
  obtain ⟨_, run_body⟩ := run_handled _ _ _ claim
  obtain ⟨parts, u, happly, hgives⟩ := then_ok run_body
  -- the values written
  have held : ∀ w ∈ written, (∃ line kind, writtenValue w
        = «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» (source w)))
      ∧ (∃ v, look env (source w) = some v) ∧ base ≠ some (source w) :=
    fun w mem => isHeld_ok w base env (all_ok _ _ hheld w mem)
  have plains : ∀ w ∈ written, plain records w := by
    intro w mem
    obtain ⟨⟨l, k, is⟩, _, other⟩ := held w mem
    refine ⟨l, k, _, is, ?_⟩
    rw [records_is]
    cases base with
    | none => exact Map.get_empty _
    | some name =>
      have differ : source w ≠ name := fun same => other (by rw [same])
      simp only
      rw [Map.get_set_other _ _ _ _ differ, Map.get_empty]
  have once : (written.map writtenName).Nodup := by
    simpa using differ_ok _ 0 (by omega) honce
  have clean : ∀ one ∈ env, «standard/string».«startsWith» one.«name» (text "#") = some (.ok false) := by
    intro one mem
    have h := all_ok _ _ hclean one mem
    simp only [bind_ok, pure_ok] at h
    obtain ⟨b, hb, h⟩ := h
    cases b
    · exact hb
    · cases h
  obtain ⟨wlen, wants⟩ := expected_ok _ _ _ _ 0 _ (by omega) hexpected
  simp only [Int.toNat_zero, Nat.zero_add, Nat.sub_zero] at wlen wants
  -- what apart gave
  rw [«split».«apart»] at happly
  obtain ⟨n, v, hn, happly⟩ := then_ok happly
  have number_is : n = number := by cases hn; rfl
  rw [number_is] at happly
  simp only [pure_bind] at happly
  have shape : ∃ given based, parts.bindings = given ∧ given = written.map (bound number)
      ∧ «split».«picked» fields given number line based 0 [] = some (.ok parts.values)
      ∧ (∀ name, base = some name → based = fields.map (fun f => match f with
          | .«Field» field kind =>
            «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» ((name ++ text ".") ++ field)))) := by
    rw [spread_is] at happly
    cases base with
    | none =>
      simp only [Option.map_none] at happly
      obtain ⟨given, w1, hg, happly⟩ := then_ok happly
      obtain ⟨values, w2, hv, happly⟩ := then_ok happly
      cases happly
      have := held_ok _ _ _ _ _ 0 [] _ _ _ plains (by omega) hg
      simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at this
      exact ⟨given, [], rfl, this, lifted_ok hv, fun _ h => by cases h⟩
    | some name =>
      simp only [Option.map_some] at happly
      have named : «split».«isName» («typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» name))
          = pure true := by simp [«split».«isName»]
      obtain ⟨is, w0, his, happly⟩ := then_ok happly
      rw [named] at his
      have : is = true := by cases his; rfl
      subst this
      simp only [ite_true] at happly
      obtain ⟨given, w1, hg, happly⟩ := then_ok happly
      obtain ⟨based, w2, hb, happly⟩ := then_ok happly
      obtain ⟨values, w3, hv, happly⟩ := then_ok happly
      cases happly
      have := held_ok _ _ _ _ _ 0 [] _ _ _ plains (by omega) hg
      simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at this
      have found : records.get name = some fields := by
        rw [records_is]; exact Map.get_set_self _ _ _
      have the : (thePlan records).records = records := rfl
      have lifted : (liftM (pure name : M Text) : E (Unit × Unit) (Empty ⊕ Empty) Text) = pure name := by
        funext s; rfl
      rw [«split».«apart»] at hb
      simp only [meant_plain, the, found, lifted, pure_bind] at hb
      obtain ⟨names, w4, hf, hb⟩ := then_ok hb
      cases hb
      have names_are := fieldNames_ok _ _ _ 0 [] _ (by omega) (lifted_ok hf)
      simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at names_are
      refine ⟨given, names, by simp, this, lifted_ok hv, fun other same => ?_⟩
      cases same
      exact names_are
  obtain ⟨given, based, bindings_are, given_is, hpicked, based_is⟩ := shape
  obtain ⟨rest, values_are, vlen, each⟩ := picked_ok _ _ _ _ _ 0 [] _ (by omega) hpicked
  simp only [List.nil_append, Int.toNat_zero, Nat.zero_add, Nat.sub_zero] at values_are vlen each
  subst values_are
  have bindings : parts.bindings = written.map (bound number) := by rw [bindings_are, given_is]
  have from_bound : ∀ x ∈ parts.bindings, ∃ w ∈ written, x = bound number w := by
    intro x mem
    rw [bindings] at mem
    obtain ⟨w, wmem, rfl⟩ := List.mem_map.mp mem
    exact ⟨w, wmem, rfl⟩
  have env_name : ∀ x v, look env x = some v → ∀ field, x ≠ part number field := by
    intro x v found field
    unfold look at found
    cases e : env.reverse.find? (fun b => b.«name» == x) with
    | none => rw [e] at found; cases found
    | some b =>
      have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some e)
      have same : b.«name» = x := by simpa using List.find?_some e
      rw [← same]
      exact unheld env b mem clean number field
  have source_of : ∀ w, source (bound number w) = source w := fun w => rfl
  have past : ∀ x v, look env x = some v → ∀ b ∈ parts.bindings, writtenName b ≠ x := by
    intro x v found b mem same
    obtain ⟨w, _, rfl⟩ := from_bound b mem
    exact env_name x v found (writtenName w) same.symm
  have right : ∀ b : Bool, «claims».«gives» parts wanted env = some (.ok b) → b = true := by
    intro b h
    refine gives_ok parts wanted env b source ?_ ?_ ?_ (by omega) ?_ h
    · intro x mem
      obtain ⟨w, wmem, rfl⟩ := from_bound x mem
      obtain ⟨⟨l, k, is⟩, _⟩ := held w wmem
      rw [show writtenValue (bound number w) = writtenValue w from rfl, is, source_of]
      rfl
    · intro x mem
      obtain ⟨w, wmem, rfl⟩ := from_bound x mem
      exact (held w wmem).2.1
    · intro x mem y ymem
      obtain ⟨w, wmem, rfl⟩ := from_bound x mem
      obtain ⟨v, found⟩ := (held w wmem).2.1
      exact past _ v found y ymem
    · intro i e gote
      obtain ⟨ilt, _⟩ := List.getElem?_eq_some_iff.mp gote
      have small : i < fields.length := by omega
      obtain ⟨v, gotv, picked⟩ := each i _ (List.getElem?_eq_getElem small)
      rw [gote] at gotv
      cases gotv
      obtain ⟨w, gotw, want⟩ := wants i _ (List.getElem?_eq_getElem small)
      refine ⟨w, gotw, fun r hr => ?_⟩
      have field_is : fields[i]? = some fields[i] := List.getElem?_eq_getElem small
      generalize fields[i] = f at picked want field_is
      obtain ⟨field, fkind⟩ := f
      unfold PartIs at picked
      unfold Wants at want
      have named : fieldName (.«Field» field fkind) = field := rfl
      rw [named] at want
      have any_is : given.any (fun x => writtenName x == part number field)
          = written.any (fun x => writtenName x == field) := by
        rw [given_is, List.any_map]
        congr 1
        funext x
        show (part number (writtenName x) == part number field) = (writtenName x == field)
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨fun h => List.append_cancel_left h, fun h => by rw [h]⟩
      dsimp only at picked
      rw [any_is] at picked
      cases found : written.find? (fun x => writtenName x == field) with
      | some x =>
        rw [found] at want
        have xmem := List.mem_of_find?_eq_some found
        have xname : writtenName x = field := by simpa using List.find?_some found
        have any : written.any (fun x => writtenName x == field) = true :=
          List.any_eq_true.mpr ⟨x, xmem, by simp [xname]⟩
        simp only [any, ite_true] at picked
        subst picked
        obtain ⟨⟨l, k, is⟩, ⟨v, found_v⟩, _⟩ := held x xmem
        have w_is : v = w := by
          have reading : reads (source x) (writtenValue x) := by rw [is]; rfl
          have := valueOf_reads _ _ _ _ reading want
          rw [found_v] at this
          exact (Option.some.inj this).symm
        have := valueOf_reads _ (part number field) _ _ (show reads (part number field)
            («typed».«TExpr».«TExpr» line fkind none («typed».«TNode».«TLocal» (part number field))) from rfl) hr
        rw [this, bindings]
        have mem : (⟨part number field, w⟩ : Named) ∈ (written.map (bound number)).map
            (fun y => ⟨writtenName y, (look env (source y)).getD []⟩) := by
          refine List.mem_map.mpr ⟨bound number x, List.mem_map.mpr ⟨x, xmem, rfl⟩, ?_⟩
          rw [source_of, found_v, w_is, show writtenName (bound number x) = part number (writtenName x) from rfl, xname]
          rfl
        refine look_held env _ _ mem ?_
        have shape : ((written.map (bound number)).map
              (fun y => (⟨writtenName y, (look env (source y)).getD []⟩ : Named))).map (·.«name»)
            = (written.map writtenName).map (part number) := by
          simp only [List.map_map]
          rfl
        rw [shape]
        exact List.Pairwise.map _ (fun a b differ same => differ (List.append_cancel_left same)) once
      | none =>
        rw [found] at want
        obtain ⟨name, base_is, found_v⟩ := want
        have any : written.any (fun x => writtenName x == field) = false := by
          rw [List.any_eq_false]
          exact List.find?_eq_none.mp found
        simp only [any, Bool.false_eq_true, ite_false] at picked
        rw [based_is name base_is, List.getElem?_map, field_is] at picked
        simp only [Option.map_some, Option.some.injEq] at picked
        subst picked
        have := valueOf_reads _ ((name ++ text ".") ++ field) _ _ (show reads ((name ++ text ".") ++ field)
            («typed».«TExpr».«TExpr» line fkind none («typed».«TNode».«TLocal» ((name ++ text ".") ++ field))) from rfl) hr
        rw [this, look_past, found_v]
        intro d there
        obtain ⟨y, ymem, rfl⟩ := List.mem_map.mp there
        exact past _ w found_v y ymem
  -- every name bound is new, and every value has its field's type
  have part_at : part number [] = (text "#s" ++ ofInt number) ++ text "." := by simp [part]
  obtain ⟨new, u1, hnew, hgives⟩ := then_ok hgives
  have new_is : new = true := by
    refine bindsNew_ok _ _ ?_ 0 _ (by omega) (lifted_ok hnew)
    intro b mem
    obtain ⟨w, _, rfl⟩ := from_bound b mem
    exact ⟨writtenName w, rfl⟩
  subst new_is
  simp only [ite_true] at hgives
  obtain ⟨kept, u2, hkept, hgives⟩ := then_ok hgives
  have kept_is : kept = true := by
    refine keepsTypes_ok _ _ ?_ 0 _ (by omega) (lifted_ok hkept)
    intro i e f gote gotf
    obtain ⟨v, gotv, picked⟩ := each i f gotf
    rw [gote] at gotv
    cases gotv
    obtain ⟨field, fkind⟩ := f
    unfold PartIs at picked
    dsimp only at picked
    split at picked
    · exact ⟨line, _, picked⟩
    · cases base with
      | none =>
        obtain ⟨w, gotw, want⟩ := wants i _ gotf
        rename_i absent
        unfold Wants at want
        cases found : written.find? (fun x => writtenName x == fieldName (.«Field» field fkind)) with
        | none => rw [found] at want; obtain ⟨_, is, _⟩ := want; cases is
        | some x =>
          have xmem := List.mem_of_find?_eq_some found
          have xname : writtenName x = field := by
            simpa [fieldName] using List.find?_some found
          refine absurd (List.any_eq_true.mpr ⟨bound number x, ?_, ?_⟩) absent
          · rw [given_is]; exact List.mem_map.mpr ⟨x, xmem, rfl⟩
          · show (part number (writtenName x) == part number field) = true
            rw [xname]; simp
      | some name =>
        rw [based_is name rfl, List.getElem?_map, gotf] at picked
        simp only [Option.map_some, Option.some.injEq] at picked
        exact ⟨line, _, picked.symm⟩
  subst kept_is
  simp only [ite_true] at hgives
  obtain ⟨given_all, u3, hall, hgives⟩ := then_ok hgives
  have : given_all = false := by cases hgives; rfl
  subst this
  have := right false (lifted_ok hall)
  cases this
