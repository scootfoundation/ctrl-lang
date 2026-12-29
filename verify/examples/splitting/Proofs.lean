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

theorem run_counted {α L : Type} (init : L) (body : E (Unit × L) (Empty ⊕ Empty) α)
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

/-! # A whole body: `rewritingKeepsResult` -/

theorem index_of {α : Type} (list : List α) (n : Nat) (v : α) (h : list[n]? = some v) :
    Trellis.index list (n : Int) = some (.ok v) := by
  unfold Trellis.index
  have : ¬ (n : Int) < 0 := by omega
  simp [this, h]
  rfl

abbrev Value := «claims».«Held»
abbrev Binding := «record held name» «claims».«Held» Text
abbrev Step := «claims».«Step»
abbrev TS := «typed».«TStmt»
abbrev Env := List Binding

def Plain (n : Text) : Prop := (35 : UInt8) ∉ n ∧ (46 : UInt8) ∉ n

def look2 (env : Env) (n : Text) : Option Value := (env.reverse.find? (fun b => b.«name» == n)).map (·.«held»)

theorem look2_nil (n : Text) : look2 [] n = none := rfl

theorem look2_snoc (env : Env) (v : Value) (m n : Text) :
    look2 (env ++ [⟨v, m⟩]) n = if m = n then some v else look2 env n := by
  unfold look2
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.find?_cons]
  by_cases h : m = n
  · simp [h]
  · have : (m == n) = false := by simpa using h
    simp [this, h]

theorem look2_mem (env : Env) (n : Text) (v : Value) (h : look2 env n = some v) :
    n ∈ env.map (·.«name») := by
  unfold look2 at h
  cases e : env.reverse.find? (fun b => b.«name» == n) with
  | none => rw [e] at h; cases h
  | some b =>
    have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some e)
    have same : b.«name» = n := by simpa using List.find?_some e
    exact List.mem_map.mpr ⟨b, mem, same⟩

theorem look2_past (env extra : Env) (n : Text) (h : ∀ b ∈ extra, b.«name» ≠ n) :
    look2 (env ++ extra) n = look2 env n := by
  unfold look2
  rw [List.reverse_append, List.find?_append]
  have : extra.reverse.find? (fun b => b.«name» == n) = none := by
    rw [List.find?_eq_none]
    intro b mem
    simpa using h b (List.mem_reverse.mp mem)
  rw [this, Option.none_or]

theorem bound_is (env : Env) (n : Text) (at' : Int) (r : Option Value) (low : -1 ≤ at')
    (high : at' < env.length) (h : «claims».«bound» env n at' = some (.ok r)) :
    r = look2 (env.take (at' + 1).toNat) n := by
  induction size : (at' + 1).toNat generalizing at' with
  | zero =>
    have : at' < 0 := by omega
    rw [«claims».«bound».eq_def] at h
    simp only [this, decide_true, if_true, pure_bind, bind_pure, pure_ok, Except.ok.injEq] at h
    subst h
    rw [List.take_zero]; rfl
  | succ k ih =>
    have low' : ¬ at' < 0 := by omega
    have high' : ¬ at' ≥ Trellis.length env := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have k_is : at'.toNat = k := by omega
    have small : k < env.length := by omega
    have got : Trellis.index env at' = some (.ok env[k]) := by
      have : at' = (k : Int) := by omega
      rw [this]; exact index_of _ _ _ (List.getElem?_eq_getElem small)
    rw [«claims».«bound».eq_def] at h
    simp only [low', high', decide_false, Bool.false_eq_true, if_false, pure_bind, got, ok_bind] at h
    rw [List.take_succ_eq_append_getElem small]
    cases here : env[k] with
    | mk held name =>
      rw [here] at h
      dsimp only at h
      rw [look2_snoc]
      by_cases same : name = n
      · have : (name == n) = true := by simpa using same
        simp only [this, if_true, pure_bind, bind_pure, pure_ok, Except.ok.injEq] at h
        rw [if_pos same]; exact h.symm
      · have : (name == n) = false := by simpa using same
        simp only [this, Bool.false_eq_true, if_false, pure_bind, bind_pure] at h
        obtain ⟨next, sub, h⟩ := (bind_ok _ _ _).mp h
        have : next = at' - 1 := ((checked_eq_ok _ _).mp sub).2.symm
        subst this
        rw [if_neg same]
        have := ih (at' - 1) (by omega) (by omega) h (by omega)
        exact this

theorem found_is (env : Env) (n : Text) (r : Option Value)
    (h : (Trellis.sub (Trellis.length env) 1 >>= fun last => «claims».«bound» env n last) = some (.ok r)) :
    r = look2 env n := by
  obtain ⟨last, sub, h⟩ := (bind_ok _ _ _).mp h
  have : last = (env.length : Int) - 1 := by
    have := ((checked_eq_ok _ _).mp sub).2.symm
    simpa [Trellis.length] using this
  subst this
  have := bound_is env n _ r (by omega) (by omega) h
  rw [this]
  have : ((env.length : Int) - 1 + 1).toNat = env.length := by omega
  rw [this, List.take_length]

/-! What the claim's expressions work out to. -/

def localAt (line : Int) (kind : «shapes».«Type») (n : Text) : TE :=
  «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» n)

theorem eval_local (l : Int) (k : «shapes».«Type») (n : Text) (env : Env) (r : Option Value)
    (h : «claims».«eval» (localAt l k n) env = some (.ok r)) : r = look2 env n := by
  unfold localAt at h
  rw [«claims».«eval».eq_def] at h
  simp only [bind_pure, pure_bind] at h
  exact found_is env n r h

def fieldOfValue (v : Option Value) (off : Int) : Option Value :=
  match v with
  | some (.«Fields» vs) => if 0 ≤ off then (vs[off.toNat]?).map .«Atom» else none
  | _ => none

theorem eval_field (l : Int) (k : «shapes».«Type») (l2 : Int) (k2 : «shapes».«Type») (n : Text) (off : Int)
    (env : Env) (r : Option Value)
    (h : «claims».«eval» («typed».«TExpr».«TExpr» l k none («typed».«TNode».«TField» (localAt l2 k2 n) off)) env
      = some (.ok r)) : r = fieldOfValue (look2 env n) off := by
  rw [«claims».«eval».eq_def] at h
  simp only [bind_pure, pure_bind] at h
  obtain ⟨found, inner, h⟩ := (bind_ok _ _ _).mp h
  rw [← eval_local _ _ _ _ _ inner]
  unfold fieldOfValue
  cases found with
  | none => simp only [pure_bind, bind_pure, pure_ok, Except.ok.injEq] at h; exact h.symm
  | some v =>
    cases v with
    | «Atom» a => simp only [pure_bind, bind_pure, pure_ok, Except.ok.injEq] at h; exact h.symm
    | «Fields» vs =>
      dsimp only at h ⊢
      by_cases low : 0 ≤ off
      · by_cases high : off < Trellis.length vs
        · have small : off.toNat < vs.length := by
            unfold Trellis.length at high; simp only [Int.ofNat_eq_natCast] at high; omega
          have got : Trellis.index vs off = some (.ok vs[off.toNat]) := by
            have : off = (off.toNat : Int) := by omega
            conv => lhs; rw [this]
            exact index_of _ _ _ (List.getElem?_eq_getElem small)
          have l' : off ≥ 0 := low
          simp only [l', high, decide_true, if_true, pure_bind, bind_pure, got, ok_bind, pure_ok,
            Except.ok.injEq] at h
          rw [if_pos low, List.getElem?_eq_getElem small]
          exact h.symm
        · have big : ¬ off.toNat < vs.length := by
            unfold Trellis.length at high; simp only [Int.ofNat_eq_natCast] at high; omega
          have l' : off ≥ 0 := low
          simp only [l', high, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, pure_bind,
            bind_pure, pure_ok, Except.ok.injEq] at h
          rw [if_pos low, List.getElem?_eq_none (by omega)]
          exact h.symm
      · have l' : ¬ off ≥ 0 := low
        simp only [l', decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure, pure_ok,
          Except.ok.injEq] at h
        rw [if_neg low]; exact h.symm

/-- The atom a field of a record being built gets. -/
theorem record_elim (layout : List Text) (written : List Written) (base : Option (List Text)) (env : Env) :
    ∀ (n : Nat) (vs : List Text), «claims».«record» layout written base env n = some (.ok (some vs)) →
      vs.length = layout.length - n ∧ ∀ i f, layout[n + i]? = some f →
        ∃ a, vs[i]? = some a ∧ «claims».«fieldAt» f written base env ((n + i : Nat) : Int) = some (.ok (some a)) := by
  intro n
  induction m : layout.length - n generalizing n with
  | zero =>
    intro vs h
    have high : (n : Int) ≥ Trellis.length layout := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«record».eq_def] at h
    simp [high, pure_ok] at h
    subst h
    exact ⟨rfl, fun i f got => by
      rw [List.getElem?_eq_none (by omega)] at got; cases got⟩
  | succ m more =>
    intro vs h
    have small : n < layout.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length layout := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«record».eq_def] at h
    simp only [low, high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure,
      index_of layout n _ (List.getElem?_eq_getElem small), ok_bind] at h
    obtain ⟨here, first, h⟩ := (bind_ok _ _ _).mp h
    cases here with
    | none => simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at h; cases h
    | some a =>
      simp only [bind_pure, pure_bind] at h
      obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
      have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
      subst this
      obtain ⟨rest, later, h⟩ := (bind_ok _ _ _).mp h
      cases rest with
      | none => simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at h; cases h
      | some more_ =>
        simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq, Option.some.injEq,
          List.singleton_append] at h
        subst h
        have ⟨len, each⟩ := more (n + 1) (by omega) more_ later
        refine ⟨by simp only [List.length_cons]; omega, fun i f got => ?_⟩
        cases i with
        | zero =>
          have : layout[n] = f := by
            rw [Nat.add_zero, List.getElem?_eq_getElem small] at got; exact Option.some.inj got
          subst this
          exact ⟨a, rfl, first⟩
        | succ j =>
          have e : n + (j + 1) = n + 1 + j := by omega
          rw [e] at got
          obtain ⟨b, gb, fb⟩ := each j f got
          exact ⟨b, by simpa using gb, by rw [e]; exact fb⟩

theorem record_intro (layout : List Text) (written : List Written) (base : Option (List Text)) (env : Env)
    (vs : List Text) (len : vs.length = layout.length)
    (each : ∀ (i : Nat) f, layout[i]? = some f → ∀ x,
      «claims».«fieldAt» f written base env (i : Int) = some (.ok x) → x = vs[i]?) :
    ∀ (n : Nat) r, «claims».«record» layout written base env n = some (.ok r) → r = some (vs.drop n) := by
  intro n
  induction m : layout.length - n generalizing n with
  | zero =>
    intro r h
    have high : (n : Int) ≥ Trellis.length layout := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«record».eq_def] at h
    simp [high, pure_ok] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]
  | succ m more =>
    intro r h
    have small : n < layout.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length layout := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«record».eq_def] at h
    simp only [low, high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure,
      index_of layout n _ (List.getElem?_eq_getElem small), ok_bind] at h
    obtain ⟨here, first, h⟩ := (bind_ok _ _ _).mp h
    have vsmall : n < vs.length := by omega
    have := each n _ (List.getElem?_eq_getElem small) here first
    rw [List.getElem?_eq_getElem vsmall] at this
    subst this
    simp only [bind_pure, pure_bind] at h
    obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
    subst this
    obtain ⟨rest, later, h⟩ := (bind_ok _ _ _).mp h
    have := more (n + 1) (by omega) rest later
    subst this
    simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq, List.singleton_append] at h
    subst h
    rw [List.drop_eq_getElem_cons vsmall]

theorem fieldAt_is (f : Text) (written : List Written) (base : Option (List Text)) (env : Env) (i : Nat)
    (x : Option Text) (h : «claims».«fieldAt» f written base env (i : Int) = some (.ok x)) :
    match written.find? (fun w => writtenName w == f) with
    | some w => «claims».«atomOf» (writtenValue w) env = some (.ok x)
    | none => x = base.bind (fun b => b[i]?) := by
  unfold «claims».«fieldAt» at h
  simp only [bind_pure, pure_bind] at h
  obtain ⟨found, got, h⟩ := (bind_ok _ _ _).mp h
  have := writtenFor_ok _ _ 0 _ (by omega) got
  simp only [Int.toNat_zero, List.drop_zero] at this
  cases e : written.find? (fun w => writtenName w == f) with
  | some w =>
    rw [e] at this
    simp only [Option.map_some] at this
    subst this
    dsimp only at h ⊢
    simpa only [bind_pure] using h
  | none =>
    rw [e] at this
    simp only [Option.map_none] at this
    subst this
    dsimp only at h ⊢
    cases base with
    | none => simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at h; exact h.symm
    | some b =>
      simp only [bind_pure, pure_bind, Option.bind_some] at h ⊢
      have l' : (i : Int) ≥ 0 := by omega
      by_cases high : (i : Int) < Trellis.length b
      · have small : i < b.length := by
          unfold Trellis.length at high; simp only [Int.ofNat_eq_natCast] at high; omega
        simp only [l', high, decide_true, if_true, pure_bind, bind_pure,
          index_of b i _ (List.getElem?_eq_getElem small), ok_bind, pure_ok, Except.ok.injEq] at h
        rw [List.getElem?_eq_getElem small]; exact h.symm
      · have big : b.length ≤ i := by
          unfold Trellis.length at high; simp only [Int.ofNat_eq_natCast] at high; omega
        simp only [l', high, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, pure_bind,
          bind_pure, pure_ok, Except.ok.injEq] at h
        rw [List.getElem?_eq_none big]; exact h.symm

theorem atomOf_local (l : Int) (k : «shapes».«Type») (n : Text) (env : Env) (x : Option Text)
    (h : «claims».«atomOf» (localAt l k n) env = some (.ok x)) :
    x = (match look2 env n with | some (.«Atom» a) => some a | _ => none) := by
  unfold «claims».«atomOf» localAt at h
  simp only [bind_pure, pure_bind] at h
  obtain ⟨last, sub, h⟩ := (bind_ok _ _ _).mp h
  obtain ⟨found, got, h⟩ := (bind_ok _ _ _).mp h
  have := found_is env n found ((bind_ok _ _ _).mpr ⟨last, sub, got⟩)
  rw [← this]
  cases found with
  | none => simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at h; exact h.symm
  | some v => cases v <;> simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at h <;> exact h.symm

/-- What a record written out works out to. -/
def recordAt (line : Int) (kind : «shapes».«Type») (spread : Option TE) (written : List Written)
    (layout : List Text) : TE :=
  «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TRecordValue» spread written layout)

theorem eval_record (l : Int) (k : «shapes».«Type») (spread : Option TE) (written : List Written)
    (layout : List Text) (env : Env) (r : Option Value)
    (h : «claims».«eval» (recordAt l k spread written layout) env = some (.ok r)) :
    match spread with
    | none => «claims».«built» layout written none env = some (.ok r)
    | some one => ∃ found, «claims».«eval» one env = some (.ok found) ∧
        (match found with
         | some (.«Fields» vs) => «claims».«built» layout written (some vs) env = some (.ok r)
         | _ => r = none) := by
  unfold recordAt at h
  rw [«claims».«eval».eq_def] at h
  simp only [bind_pure, pure_bind] at h
  cases spread with
  | none => simpa only [bind_pure, pure_bind] using h
  | some one =>
    simp only [bind_pure, pure_bind] at h
    obtain ⟨found, got, h⟩ := (bind_ok _ _ _).mp h
    refine ⟨found, got, ?_⟩
    cases found with
    | none => simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at h; exact h.symm
    | some v =>
      cases v with
      | «Atom» a => simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at h; exact h.symm
      | «Fields» vs => simpa only [bind_pure] using h

theorem built_is (layout : List Text) (written : List Written) (base : Option (List Text)) (env : Env)
    (r : Option Value) (h : «claims».«built» layout written base env = some (.ok r)) :
    ∃ x, «claims».«record» layout written base env 0 = some (.ok x) ∧ r = x.map .«Fields» := by
  unfold «claims».«built» at h
  try simp only [bind_pure, pure_bind] at h
  obtain ⟨x, got, h⟩ := (bind_ok _ _ _).mp h
  refine ⟨x, got, ?_⟩
  cases x <;> simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at h <;> exact h.symm

/-! Names with neither mark. -/

theorem dot : text "." = [46] := by decide +kernel
theorem hash : text "#s" = [35, 115] := by decide +kernel
theorem hashMark : text "#" = [35] := by decide +kernel

theorem matchesAt_no (name : Text) (m : UInt8) (at' : Nat)
    (h : «standard/string».«matchesAt» name [m] (at' : Int) 0 = some (.ok false)) : name[at']? ≠ some m := by
  intro here
  obtain ⟨small, is⟩ := List.getElem?_eq_some_iff.mp here
  rw [«standard/string».«matchesAt».eq_def] at h
  have one : ((0 : Int) == Trellis.length [m]) = false := by unfold Trellis.length; rfl
  simp only [one, Bool.false_eq_true, if_false, pure_bind, bind_pure] at h
  obtain ⟨sum, add, h⟩ := (bind_ok _ _ _).mp h
  have : sum = (at' : Int) := by have := add_ok _ _ _ add; omega
  subst this
  have left : Trellis.byteAt name (at' : Int) = pure (Int.ofNat m.toNat) := by
    unfold Trellis.byteAt
    rw [index_of name at' m here]; rfl
  have right : Trellis.byteAt [m] 0 = pure (Int.ofNat m.toNat) := by
    unfold Trellis.byteAt
    rw [show Trellis.index [m] (0 : Int) = some (.ok m) from index_of [m] 0 m rfl]; rfl
  simp only [left, right, pure_bind, bne_self_eq_false, Bool.false_eq_true, if_false] at h
  obtain ⟨next, add', h⟩ := (bind_ok _ _ _).mp h
  have : next = 1 := by have := add_ok _ _ _ add'; omega
  subst this
  rw [«standard/string».«matchesAt».eq_def] at h
  have full : ((1 : Int) == Trellis.length [m]) = true := by
    unfold Trellis.length; rfl
  simp [full, pure_ok] at h

theorem findFrom_none (name : Text) (m : UInt8) : ∀ (at' : Nat),
    «standard/string».«findFrom» name [m] (at' : Int) = some (.ok none) → ∀ j, at' ≤ j → name[j]? ≠ some m := by
  intro at'
  induction k : name.length - at' generalizing at' with
  | zero =>
    intro _ j le
    rw [List.getElem?_eq_none (by omega)]; simp
  | succ k more =>
    intro h j le
    rw [«standard/string».«findFrom».eq_def] at h
    obtain ⟨last, sub, h⟩ := (bind_ok _ _ _).mp h
    have : last = (name.length : Int) - 1 := by
      have := ((checked_eq_ok _ _).mp sub).2.symm
      simpa [Trellis.length] using this
    subst this
    have inside : ¬ ((at' : Int) > (name.length : Int) - 1) := by omega
    simp only [inside, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure] at h
    obtain ⟨found, asked, h⟩ := (bind_ok _ _ _).mp h
    cases found with
    | true => simp [pure_ok] at h
    | false =>
      simp only [Bool.false_eq_true, if_false, pure_bind, bind_pure] at h
      obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
      have : next = ((at' + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
      subst this
      by_cases here : j = at'
      · subst here; exact matchesAt_no name m _ asked
      · exact more (at' + 1) (by omega) h j (by omega)

theorem lacks_ok (name : Text) (m : UInt8) (h : «claims».«lacks» name [m] = some (.ok true)) : m ∉ name := by
  unfold «claims».«lacks» «standard/string».«find» at h
  try simp only [bind_pure, pure_bind] at h
  obtain ⟨found, got, h⟩ := (bind_ok _ _ _).mp h
  cases found with
  | some _ => simp [pure_ok] at h
  | none =>
    intro mem
    obtain ⟨j, small, is⟩ := List.mem_iff_getElem.mp mem
    exact findFrom_none name m 0 got j (by omega) (by rw [List.getElem?_eq_getElem small, is])

theorem isPlain_ok (name : Text) (h : «claims».«isPlain» name = some (.ok true)) : Plain name := by
  unfold «claims».«isPlain» at h
  try simp only [bind_pure, pure_bind] at h
  obtain ⟨first, one, h⟩ := (bind_ok _ _ _).mp h
  cases first with
  | false => simp [pure_ok] at h
  | true =>
    simp only [if_true, bind_pure] at h
    rw [hashMark] at one; rw [dot] at h
    exact ⟨lacks_ok name 35 one, lacks_ok name 46 h⟩

/-- A field's name, under the name of its record. -/
def dotted (n f : Text) : Text := (n ++ text ".") ++ f


theorem dotted_not_plain (n f : Text) : ¬ Plain (dotted n f) := fun h =>
  h.2 (by simp [dotted, dot])

theorem dotted_inj (n m f g : Text) (hn : Plain n) (hm : Plain m) (h : dotted n f = dotted m g) :
    n = m ∧ f = g := by
  unfold dotted at h
  rw [dot] at h
  simp only [List.append_assoc, List.singleton_append] at h
  have key : ∀ (a b : Text), (46 : UInt8) ∉ a → (46 : UInt8) ∉ b → a ++ 46 :: f = b ++ 46 :: g → a = b ∧ f = g := by
    intro a
    induction a with
    | nil =>
      intro b _ hb e
      cases b with
      | nil => exact ⟨rfl, by simpa using e⟩
      | cons y ys =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
        exact absurd (show (46 : UInt8) ∈ y :: ys by rw [← e.1]; exact List.mem_cons_self) hb
    | cons x xs ih =>
      intro b ha hb e
      cases b with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
        exact absurd (show (46 : UInt8) ∈ x :: xs by rw [e.1]; exact List.mem_cons_self) ha
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at e
        have := ih ys (fun m => ha (List.mem_cons_of_mem _ m)) (fun m => hb (List.mem_cons_of_mem _ m)) e.2
        exact ⟨by rw [e.1, this.1], this.2⟩
  exact key n m hn.2 hm.2 h

/-! Comparing what came out. -/

theorem alike_self (list : List Text) : ∀ (n : Nat) (r : Bool),
    «claims».«alike» list list (n : Int) = some (.ok r) → r = true := by
  intro n
  induction m : list.length - n generalizing n with
  | zero =>
    intro r h
    rw [«claims».«alike».eq_def] at h
    have high : (n : Int) ≥ Trellis.length list := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, pure_ok] at h
    exact h
  | succ m more =>
    intro r h
    have small : n < list.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length list := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«alike».eq_def] at h
    simp only [bne_self_eq_false, low, high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind,
      bind_pure, index_of list n _ (List.getElem?_eq_getElem small), ok_bind, beq_self_eq_true, if_true] at h
    obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
    subst this
    exact more (n + 1) (by omega) r h

theorem sameHeld_self (v : Value) (r : Bool) (h : «claims».«sameHeld» v v = some (.ok r)) : r = true := by
  unfold «claims».«sameHeld» at h
  cases v with
  | «Atom» a => simp [pure_ok] at h; exact h
  | «Fields» vs =>
    try simp only [bind_pure, pure_bind] at h
    exact alike_self vs 0 r h

/-! What rewritten statements bind. -/

inductive Runs : List TS → Env → Env → Prop where
  | nil (env : Env) : Runs [] env env
  | cons {line : Int} {name : Text} {value : TE} {m a : Bool} {rest : List TS} {env after : Env} {v : Value}
      (works : ∀ r, «claims».«eval» value env = some (.ok r) → r = some v)
      (more : Runs rest (env ++ [⟨v, name⟩]) after) :
      Runs (.«TLet» line name value m a :: rest) env after

theorem Runs.append {one two : List TS} {a b c : Env} (x : Runs one a b) (y : Runs two b c) :
    Runs (one ++ two) a c := by
  induction x with
  | nil => exact y
  | cons works _ ih => exact .cons works (ih y)

theorem gave_runs (lets : List TS) (env after : Env) (runs : Runs lets env after) (wanted : Value)
    (line : Int) (result : TE) (w : Value)
    (last : ∀ r, «claims».«eval» result after = some (.ok r) → r = some w) :
    ∀ (before : List TS) (b : Bool),
      «claims».«gave» (before ++ lets ++ [.«TReturn» line (some result)]) (before.length : Int) env wanted
        = some (.ok b) → «claims».«sameHeld» w wanted = some (.ok b) := by
  induction runs with
  | nil env =>
    intro before b h
    have got : (before ++ [] ++ [(.«TReturn» line (some result) : TS)])[before.length]?
        = some (.«TReturn» line (some result)) := by simp
    have low : ¬ (before.length : Int) < 0 := by omega
    have high : ¬ (before.length : Int) ≥ Trellis.length (before ++ [] ++ [(.«TReturn» line (some result) : TS)]) := by
      unfold Trellis.length; simp [Int.ofNat_eq_natCast]; try omega
    rw [«claims».«gave».eq_def] at h
    simp only [low, high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure,
      index_of _ _ _ got, ok_bind] at h
    obtain ⟨r, ran, h⟩ := (bind_ok _ _ _).mp h
    have := last r ran
    subst this
    simpa only [bind_pure] using h
  | @cons l name value m a rest env after v works more ih =>
    intro before b h
    have all : before ++ ((.«TLet» l name value m a : TS) :: rest) ++ [.«TReturn» line (some result)]
        = (before ++ [.«TLet» l name value m a]) ++ rest ++ [.«TReturn» line (some result)] := by simp
    have got : (before ++ ((.«TLet» l name value m a : TS) :: rest) ++ [.«TReturn» line (some result)])[before.length]?
        = some (.«TLet» l name value m a) := by simp
    have low : ¬ (before.length : Int) < 0 := by omega
    have high : ¬ (before.length : Int) ≥ Trellis.length
        (before ++ ((.«TLet» l name value m a : TS) :: rest) ++ [.«TReturn» line (some result)]) := by
      unfold Trellis.length; simp [Int.ofNat_eq_natCast]; omega
    rw [«claims».«gave».eq_def] at h
    simp only [low, high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure,
      index_of _ _ _ got, ok_bind] at h
    obtain ⟨r, ran, h⟩ := (bind_ok _ _ _).mp h
    have := works r ran
    subst this
    simp only [bind_pure, pure_bind] at h
    obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
    have : next = ((before ++ [(.«TLet» l name value m a : TS)]).length : Int) := by
      have := add_ok _ _ _ add; simp; omega
    subst this
    rw [all] at h
    exact ih last (before ++ [.«TLet» l name value m a]) b h

/-! What the checker's part of the claim says about the steps. -/

abbrev Shape := «record fields name» (List Field) Text

def stepName : Step → Text
  | .«Writes» n _ _ _ _ => n
  | .«Reads» n _ _ => n

def localValue (w : Written) : Prop :=
  ∃ line kind src, writtenValue w = localAt line kind src ∧ Plain src

inductive Fit : List Text → List Shape → List Step → Prop where
  | nil (names : List Text) (shapes : List Shape) : Fit names shapes []
  | writes {names : List Text} {shapes : List Shape} {name : Text} {fields : List Field} {written : List Written}
      {base : Option Text} {p : Bool} {rest : List Step}
      (plainName : Plain name) (fresh : name ∉ names)
      (labels : ∀ f ∈ fields, Plain (fieldName f))
      (labelsOnce : (fields.map fieldName).Nodup)
      (writtenOnce : (written.map writtenName).Nodup)
      (into : ∀ w ∈ written, writtenName w ∈ fields.map fieldName ∧ localValue w)
      (same : ∀ s ∈ shapes, base = some s.«name» → fields.map fieldName = s.«fields».map fieldName)
      (more : Fit (names ++ [name]) (shapes ++ [⟨fields, name⟩]) rest) :
      Fit names shapes (.«Writes» name fields written base p :: rest)
  | reads {names : List Text} {shapes : List Shape} {name record : Text} {offset : Int} {rest : List Step}
      (plainName : Plain name) (fresh : name ∉ names)
      (more : Fit (names ++ [name]) shapes rest) :
      Fit names shapes (.«Reads» name record offset :: rest)

theorem named_ok (names : List Text) (name : Text) (at' : Int) (low : 0 ≤ at') (b : Bool)
    (h : «claims».«named» names name at' = some (.ok b)) : b = false → name ∉ names.drop at'.toNat := by
  intro is
  subst is
  induction size : names.length - at'.toNat generalizing at' with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length names := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    have small : at'.toNat < names.length := by omega
    have got : Trellis.index names at' = some (.ok names[at'.toNat]) := by
      have e : at' = (at'.toNat : Int) := by omega
      conv => lhs; rw [e]
      exact index_of _ _ _ (List.getElem?_eq_getElem small)
    rw [«claims».«named».eq_def] at h
    simp only [low', high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure, got,
      ok_bind] at h
    rw [List.drop_eq_getElem_cons small, List.mem_cons, not_or]
    by_cases e : names[at'.toNat] = name
    · have : (names[at'.toNat] == name) = true := by simpa using e
      simp [this, pure_ok] at h
    · have : (names[at'.toNat] == name) = false := by simpa using e
      simp only [this, Bool.false_eq_true, if_false, pure_bind, bind_pure] at h
      obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
      have next_is : next = at' + 1 := add_ok _ _ _ add
      subst next_is
      have := ih (at' + 1) (by omega) h (by omega)
      have n1 : (at' + 1).toNat = at'.toNat + 1 := by omega
      rw [n1] at this
      exact ⟨fun c => e c.symm, this⟩

theorem alike_eq (first second : List Text) : ∀ (n : Nat),
    «claims».«alike» first second (n : Int) = some (.ok true) →
      first.length = second.length ∧ first.drop n = second.drop n := by
  intro n
  induction m : first.length - n generalizing n with
  | zero =>
    intro h
    rw [«claims».«alike».eq_def] at h
    by_cases len : first.length = second.length
    · exact ⟨len, by rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]⟩
    · have : (Trellis.length first != Trellis.length second) = true := by
        unfold Trellis.length; simp; omega
      simp [this, pure_ok] at h
  | succ m more =>
    intro h
    rw [«claims».«alike».eq_def] at h
    by_cases len : first.length = second.length
    · have l : (Trellis.length first != Trellis.length second) = false := by
        unfold Trellis.length; simp; omega
      have s1 : n < first.length := by omega
      have s2 : n < second.length := by omega
      have low : ¬ (n : Int) < 0 := by omega
      have h1 : ¬ (n : Int) ≥ Trellis.length first := by
        unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
      have h2 : ¬ (n : Int) ≥ Trellis.length second := by
        unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
      simp only [l, low, h1, h2, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure,
        index_of first n _ (List.getElem?_eq_getElem s1), index_of second n _ (List.getElem?_eq_getElem s2),
        ok_bind] at h
      by_cases e : first[n] = second[n]
      · have : (first[n] == second[n]) = true := by simpa using e
        simp only [this, if_true, bind_pure] at h
        obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
        have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
        subst this
        obtain ⟨_, rest⟩ := more (n + 1) (by omega) h
        exact ⟨len, by rw [List.drop_eq_getElem_cons s1, List.drop_eq_getElem_cons s2, e, rest]⟩
      · have : (first[n] == second[n]) = false := by simpa using e
        simp [this, pure_ok] at h
    · have : (Trellis.length first != Trellis.length second) = true := by
        unfold Trellis.length; simp; omega
      simp [this, pure_ok] at h

theorem named_is_mem (names : List Text) (name : Text) (at' : Int) (low : 0 ≤ at')
    (h : «claims».«named» names name at' = some (.ok true)) : name ∉ names.drop at'.toNat → False := by
  induction size : names.length - at'.toNat generalizing at' with
  | zero =>
    have high : at' ≥ Trellis.length names := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«named».eq_def] at h
    simp [low', high, pure_ok] at h
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length names := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    have small : at'.toNat < names.length := by omega
    have got : Trellis.index names at' = some (.ok names[at'.toNat]) := by
      have e : at' = (at'.toNat : Int) := by omega
      conv => lhs; rw [e]
      exact index_of _ _ _ (List.getElem?_eq_getElem small)
    rw [«claims».«named».eq_def] at h
    simp only [low', high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure, got,
      ok_bind] at h
    intro no
    rw [List.drop_eq_getElem_cons small, List.mem_cons, not_or] at no
    have this : (names[at'.toNat] == name) = false := by simpa using fun c => no.1 c.symm
    simp only [this, Bool.false_eq_true, if_false, pure_bind, bind_pure] at h
    obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
    have next_is : next = at' + 1 := add_ok _ _ _ add
    subst next_is
    have n1 : (at' + 1).toNat = at'.toNat + 1 := by omega
    exact ih (at' + 1) (by omega) h (by omega) (by rw [n1]; exact no.2)

theorem sameShape_ok (base : Option Text) (fields : List Field) (shapes : List Shape) (at' : Int) (low : 0 ≤ at')
    (h : «claims».«sameShape» base fields shapes at' = some (.ok true)) :
    ∀ s ∈ shapes.drop at'.toNat, base = some s.«name» → fields.map fieldName = s.«fields».map fieldName := by
  induction size : shapes.length - at'.toNat generalizing at' with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length shapes := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    have small : at'.toNat < shapes.length := by omega
    have got : Trellis.index shapes at' = some (.ok shapes[at'.toNat]) := by
      have e : at' = (at'.toNat : Int) := by omega
      conv => lhs; rw [e]
      exact index_of _ _ _ (List.getElem?_eq_getElem small)
    rw [«claims».«sameShape».eq_def] at h
    simp only [low', high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure, got,
      ok_bind] at h
    obtain ⟨same, asked, h⟩ := (bind_ok _ _ _).mp h
    cases same with
    | false => simp [pure_ok] at h
    | true =>
      simp only [if_true, bind_pure] at h
      obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
      have next_is : next = at' + 1 := add_ok _ _ _ add
      subst next_is
      have later := ih (at' + 1) (by omega) h (by omega)
      have n1 : (at' + 1).toNat = at'.toNat + 1 := by omega
      rw [n1] at later
      intro s mem is
      rw [List.drop_eq_getElem_cons small, List.mem_cons] at mem
      rcases mem with rfl | mem
      · rw [is] at asked
        dsimp only at asked
        have e : (shapes[at'.toNat].«name» != shapes[at'.toNat].«name») = false := by simp
        simp only [e, Bool.false_eq_true, if_false, pure_bind, bind_pure] at asked
        rw [map_is _ _ nameOf_is, pure_bind, map_is _ _ nameOf_is, pure_bind] at asked
        have := (alike_eq _ _ 0 asked).2
        simpa using this
      · exact later s mem is

theorem isLocalValue_ok (w : Written) (h : «claims».«isLocalValue» w = some (.ok true)) : localValue w := by
  unfold «claims».«isLocalValue» at h
  cases w with
  | «TFieldValue» name value =>
    cases value with
    | «TExpr» l k c node =>
      try simp only [bind_pure, pure_bind] at h
      cases c with
      | some _ => simp [pure_ok] at h
      | none =>
        try simp only [bind_pure, pure_bind] at h
        cases node
        case «TLocal» src =>
          try simp only [bind_pure, pure_bind] at h
          exact ⟨l, k, src, rfl, isPlain_ok src h⟩
        all_goals simp [pure_ok] at h

theorem and_then {x y : M Bool}
    (h : (x >>= fun a => if a = true then y else pure false) = some (.ok true)) :
    x = some (.ok true) ∧ y = some (.ok true) := by
  obtain ⟨a, got, h⟩ := (bind_ok _ _ _).mp h
  cases a with
  | false => simp [pure_ok] at h
  | true => exact ⟨got, by simpa using h⟩

theorem fit_ok (steps : List Step) (at' : Int) (names : List Text) (shapes : List Shape) (low : 0 ≤ at')
    (h : «claims».«fit» steps at' names shapes = some (.ok true)) : Fit names shapes (steps.drop at'.toNat) := by
  induction size : steps.length - at'.toNat generalizing at' names shapes with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; exact .nil _ _
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length steps := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    have small : at'.toNat < steps.length := by omega
    have n1 : (at' + 1).toNat = at'.toNat + 1 := by omega
    have got : Trellis.index steps at' = some (.ok steps[at'.toNat]) := by
      have e : at' = (at'.toNat : Int) := by omega
      conv => lhs; rw [e]
      exact index_of _ _ _ (List.getElem?_eq_getElem small)
    rw [«claims».«fit».eq_def] at h
    simp only [low', high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure, got,
      ok_bind] at h
    rw [List.drop_eq_getElem_cons small]
    cases e : steps[at'.toNat] with
    | «Writes» name fields written base p =>
      rw [e] at h
      dsimp only at h
      rw [map_is _ _ nameOf_is, pure_bind] at h
      try simp only [bind_pure, pure_bind] at h
      obtain ⟨plainName, h⟩ := and_then h
      obtain ⟨b, asked, h⟩ := (bind_ok _ _ _).mp h
      have absent : name ∉ names := by
        cases b with
        | true => simp [pure_ok] at h
        | false => simpa using named_ok names name 0 (by omega) false asked rfl
      cases b with
      | true => simp [pure_ok] at h
      | false =>
      simp only [Bool.not_false, if_true] at h
      obtain ⟨labels, h⟩ := and_then h
      obtain ⟨labelsOnce, h⟩ := and_then h
      rw [map_is _ _ writtenName_is, pure_bind] at h
      obtain ⟨once, h⟩ := and_then h
      obtain ⟨values, h⟩ := and_then h
      obtain ⟨shape, h⟩ := and_then h
      obtain ⟨next, add, more⟩ := (bind_ok _ _ _).mp h
      have next_is : next = at' + 1 := add_ok _ _ _ add
      subst next_is
      have later := ih (at' + 1) _ _ (by omega) more (by omega)
      rw [n1] at later
      refine .writes (isPlain_ok _ plainName) absent ?_ ?_ ?_ ?_ ?_ later
      · intro f mem
        exact isPlain_ok _ (all_ok _ _ labels _ (List.mem_map.mpr ⟨f, mem, rfl⟩))
      · simpa using differ_ok _ 0 (by omega) labelsOnce
      · simpa using differ_ok _ 0 (by omega) once
      · intro w mem
        have one := all_ok _ _ values w mem
        rw [writtenName_is, pure_bind] at one
        try simp only [bind_pure] at one
        obtain ⟨isField, isValue⟩ := and_then one
        refine ⟨?_, isLocalValue_ok _ isValue⟩
        obtain ⟨n, isName⟩ : ∃ n, writtenName w = n := ⟨_, rfl⟩
        rw [isName] at isField ⊢
        apply Classical.byContradiction
        intro no
        exact named_is_mem _ _ 0 (by omega) isField (by simpa using no)
      · simpa using sameShape_ok _ _ _ 0 (by omega) shape
    | «Reads» name record offset =>
      rw [e] at h
      dsimp only at h
      try simp only [bind_pure, pure_bind] at h
      obtain ⟨plainName, h⟩ := and_then h
      obtain ⟨b, asked, h⟩ := (bind_ok _ _ _).mp h
      cases b with
      | true => simp [pure_ok] at h
      | false =>
      have absent : name ∉ names := by simpa using named_ok names name 0 (by omega) false asked rfl
      simp only [Bool.not_false, if_true] at h
      obtain ⟨next, add, more⟩ := (bind_ok _ _ _).mp h
      have next_is : next = at' + 1 := add_ok _ _ _ add
      subst next_is
      have later := ih (at' + 1) _ _ (by omega) more (by omega)
      rw [n1] at later
      exact .reads (isPlain_ok _ plainName) absent later

def choose (done : Records) : Step → Records
  | .«Writes» name fields _ _ true => done.set name fields
  | _ => done

theorem chosen_ok (steps : List Step) (at' : Int) (done out : Records) (low : 0 ≤ at')
    (h : «claims».«chosen» steps at' done = some (.ok out)) : out = (steps.drop at'.toNat).foldl choose done := by
  induction size : steps.length - at'.toNat generalizing at' done with
  | zero =>
    have high : at' ≥ Trellis.length steps := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«chosen».eq_def] at h
    simp [low', high, pure_ok] at h
    rw [List.drop_eq_nil_of_le (by omega)]
    exact h.symm
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length steps := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    have small : at'.toNat < steps.length := by omega
    have n1 : (at' + 1).toNat = at'.toNat + 1 := by omega
    have got : Trellis.index steps at' = some (.ok steps[at'.toNat]) := by
      have e : at' = (at'.toNat : Int) := by omega
      conv => lhs; rw [e]
      exact index_of _ _ _ (List.getElem?_eq_getElem small)
    rw [«claims».«chosen».eq_def] at h
    simp only [low', high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure, got,
      ok_bind] at h
    rw [List.drop_eq_getElem_cons small, List.foldl_cons]
    cases e : steps[at'.toNat] with
    | «Writes» name fields written base p =>
      rw [e] at h
      dsimp only at h
      obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
      have next_is : next = at' + 1 := add_ok _ _ _ add
      subst next_is
      cases p
      · simp only [Bool.false_eq_true, if_false, pure_bind, bind_pure] at h
        have := ih (at' + 1) _ (by omega) h (by omega)
        rwa [n1] at this
      · simp only [if_true, pure_bind, bind_pure] at h
        have := ih (at' + 1) _ (by omega) h (by omega)
        rwa [n1] at this
    | «Reads» name record offset =>
      rw [e] at h
      dsimp only at h
      obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
      have next_is : next = at' + 1 := add_ok _ _ _ add
      subst next_is
      have := ih (at' + 1) _ (by omega) h (by omega)
      rwa [n1] at this

/-- What `records` says about the name one step binds. -/
def Good (records : Records) : Step → Prop
  | .«Writes» name fields _ _ p => records.get name = if p then some fields else none
  | .«Reads» name _ _ => records.get name = none

theorem fit_fresh {names : List Text} {shapes : List Shape} {steps : List Step} (h : Fit names shapes steps) :
    (steps.map stepName).Nodup ∧ (∀ n ∈ steps.map stepName, n ∉ names ∧ Plain n) := by
  induction h with
  | nil => simp
  | writes plainName fresh _ _ _ _ _ _ ih =>
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun mem => (ih.2 _ mem).1 (by simp [stepName]), ih.1⟩
    · intro n mem
      rw [List.map_cons, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨fresh, plainName⟩
      · exact ⟨fun c => (ih.2 _ mem).1 (List.mem_append_left _ c), (ih.2 _ mem).2⟩
  | reads plainName fresh _ ih =>
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun mem => (ih.2 _ mem).1 (by simp [stepName]), ih.1⟩
    · intro n mem
      rw [List.map_cons, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨fresh, plainName⟩
      · exact ⟨fun c => (ih.2 _ mem).1 (List.mem_append_left _ c), (ih.2 _ mem).2⟩

theorem choose_other (done : Records) (s : Step) (n : Text) (h : stepName s ≠ n) :
    (choose done s).get n = done.get n := by
  cases s with
  | «Writes» name fields written base p =>
    cases p
    · rfl
    · exact Map.get_set_other _ _ _ _ (fun c => h (by simpa [stepName] using c.symm))
  | «Reads» => rfl

theorem fold_other (steps : List Step) : ∀ (done : Records) (n : Text), n ∉ steps.map stepName →
    (steps.foldl choose done).get n = done.get n := by
  induction steps with
  | nil => intros; rfl
  | cons s rest ih =>
    intro done n h
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ _ h.2, choose_other _ _ _ (fun c => h.1 c.symm)]

theorem fold_good (steps : List Step) : ∀ (done : Records), (steps.map stepName).Nodup →
    (∀ n ∈ steps.map stepName, done.get n = none) → ∀ s ∈ steps, Good (steps.foldl choose done) s := by
  induction steps with
  | nil => intro _ _ _ s mem; cases mem
  | cons a rest ih =>
    intro done once empty s mem
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · have here : (rest.foldl choose (choose done s)).get (stepName s) = (choose done s).get (stepName s) :=
        fold_other _ _ _ once.1
      have was := empty (stepName s) (by simp)
      cases s with
      | «Writes» name fields written base p =>
        unfold Good
        simp only [stepName] at here was
        dsimp only
        rw [here]
        cases p
        · exact was
        · exact Map.get_set_self _ _ _
      | «Reads» name record offset =>
        unfold Good
        simp only [stepName] at here was
        dsimp only
        rw [here]; exact was
    · refine ih _ once.2 (fun n m => ?_) s mem
      rw [choose_other _ _ _ (fun c => once.1 (c ▸ m))]
      exact empty n (List.mem_cons_of_mem _ m)

/-! What the rewrite makes of each expression. -/

theorem isNone_none : «split».«isNone» (none : Option «typed».«Coercion») = pure true := by
  simp [«split».«isNone»]

theorem lifted_pure {σ ε α : Type} (a : α) : (liftM (pure a : M α) : E σ ε α) = pure a := by
  funext s; rfl

variable {σ ε : Type} (S : «split».«Splitting».Ops σ ε) (T : «types».«Types».Ops σ ε)

theorem meant_is (records : Records) (name : Text) :
    (liftM («split».«meant» (thePlan records) name) : E σ ε Text) = pure name := by
  rw [meant_plain, lifted_pure]

theorem local_stays (records : Records) (line : Int) (kind : «shapes».«Type») (n : Text)
    (free : records.get n = none) (last ends : Bool) :
    «split».«inExpr» S T (thePlan records) (localAt line kind n) last ends = pure (localAt line kind n) := by
  unfold localAt
  rw [«split».«inExpr».eq_def]
  dsimp only
  have : (thePlan records).records = records := rfl
  cases last <;> simp only [if_true, Bool.false_eq_true, if_false, isNone_none, lifted_pure, pure_bind] <;>
    rw [«split».«inNode».eq_def] <;> simp [meant_is, this, free]

theorem local_rebuilt (records : Records) (line : Int) (kind : «shapes».«Type») (n : Text) (fr : List Field)
    (split' : records.get n = some fr) (last ends : Bool) (s t : σ) (e : TE)
    (h : «split».«inExpr» S T (thePlan records) (localAt line kind n) last ends s = some (.ok e, t)) :
    ∃ node, «split».«rebuilt» n fr line = some (.ok node) ∧
      e = «typed».«TExpr».«TExpr» line kind none node := by
  unfold localAt at h
  rw [«split».«inExpr».eq_def] at h
  dsimp only at h
  have : (thePlan records).records = records := rfl
  have inner : ∀ (l : Bool) (s u : σ) (node : «typed».«TNode»),
      «split».«inNode» S T (thePlan records) («typed».«TNode».«TLocal» n) line kind l ends s = some (.ok node, u) →
        «split».«rebuilt» n fr line = some (.ok node) := by
    intro l s u node h
    rw [«split».«inNode».eq_def] at h
    simp only [meant_is, pure_bind, this, split'] at h
    cases ends
    · simp only [Bool.not_false, if_true] at h
      obtain ⟨_, _, _, h⟩ := then_ok h
      exact lifted_ok h
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, pure_bind] at h
      exact lifted_ok h
  cases last
  · simp only [Bool.false_eq_true, if_false, pure_bind] at h
    obtain ⟨node, u, got, h⟩ := then_ok h
    cases h
    exact ⟨node, inner _ _ _ _ got, rfl⟩
  · simp only [if_true, isNone_none, lifted_pure, pure_bind] at h
    obtain ⟨node, u, got, h⟩ := then_ok h
    cases h
    exact ⟨node, inner _ _ _ _ got, rfl⟩

theorem paired_ok (names : List Text) (values : List TE) (same : values.length = names.length) :
    ∀ (n : Nat) (done out : List Written),
      «split».«paired» names values (n : Int) done = some (.ok out) →
        out = done ++ List.zipWith .«TFieldValue» (names.drop n) (values.drop n) := by
  intro n
  induction m : names.length - n generalizing n with
  | zero =>
    intro done out h
    have high : (n : Int) ≥ Trellis.length names := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«paired».eq_def] at h
    simp [high, pure_ok] at h
    rw [List.drop_eq_nil_of_le (show names.length ≤ n by omega)]
    simp [h]
  | succ m more =>
    intro done out h
    have s1 : n < names.length := by omega
    have s2 : n < values.length := by omega
    have high : ¬ (n : Int) ≥ Trellis.length names := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«paired».eq_def] at h
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure] at h
    obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
    subst this
    simp only [index_of names n _ (List.getElem?_eq_getElem s1), index_of values n _ (List.getElem?_eq_getElem s2),
      ok_bind] at h
    rw [more (n + 1) (by omega) _ _ h, List.drop_eq_getElem_cons s1, List.drop_eq_getElem_cons s2,
      List.zipWith_cons_cons, List.append_assoc]
    rfl

/-- The record a split name holds, written out from its fields. -/
def dottedExpr (line : Int) (n : Text) : Field → TE
  | .«Field» f kind => localAt line kind (dotted n f)

theorem rebuilt_ok (n : Text) (fr : List Field) (line : Int) (node : «typed».«TNode»)
    (h : «split».«rebuilt» n fr line = some (.ok node)) :
    node = «typed».«TNode».«TRecordValue» none
      (List.zipWith .«TFieldValue» (fr.map fieldName) (fr.map (dottedExpr line n))) (fr.map fieldName) := by
  unfold «split».«rebuilt» at h
  try simp only [bind_pure, pure_bind] at h
  obtain ⟨values, got, h⟩ := (bind_ok _ _ _).mp h
  have values_are := fieldNames_ok _ _ _ 0 [] _ (by omega) got
  simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at values_are
  have same : values = fr.map (dottedExpr line n) := by
    rw [values_are]
    apply List.map_congr_left
    intro f _
    cases f; rfl
  subst same
  rw [map_is (fun f => (do pure (← «split».«nameOfField» f) : M Text)) fieldName
    (fun f => by cases f; simp [«split».«nameOfField», fieldName]), pure_bind] at h
  obtain ⟨written, paired, h⟩ := (bind_ok _ _ _).mp h
  have := paired_ok (fr.map fieldName) (fr.map (dottedExpr line n)) (by simp) 0 [] _ paired
  simp only [List.drop_zero, List.nil_append] at this
  simp only [pure_ok, Except.ok.injEq] at h
  rw [← h, this]

theorem find_named (written : List Written) (once : (written.map writtenName).Nodup) (w : Written)
    (mem : w ∈ written) : written.find? (fun x => writtenName x == writtenName w) = some w := by
  induction written with
  | nil => cases mem
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · have : (writtenName a == writtenName w) = false := by
        simpa using fun c : writtenName a = writtenName w => once.1 (c ▸ List.mem_map.mpr ⟨w, mem, rfl⟩)
      rw [this]
      exact ih once.2 mem

/-- Every field of `fr`, under the name `n`, holds what `vs` has for it. -/
def Held' (env : Env) (n : Text) (fr : List Field) (vs : List Text) : Prop :=
  vs.length = fr.length ∧ ∀ (i : Nat) f, fr[i]? = some f →
    ∃ a, vs[i]? = some a ∧ look2 env (dotted n (fieldName f)) = some (.«Atom» a)

theorem rebuilt_eval (env : Env) (n : Text) (fr : List Field) (vs : List Text) (line : Int)
    (kind : «shapes».«Type») (node : «typed».«TNode») (once : (fr.map fieldName).Nodup) (held : Held' env n fr vs)
    (h : «split».«rebuilt» n fr line = some (.ok node)) (r : Option Value)
    (works : «claims».«eval» («typed».«TExpr».«TExpr» line kind none node) env = some (.ok r)) :
    r = some (.«Fields» vs) := by
  rw [rebuilt_ok n fr line node h] at works
  have built := eval_record _ _ _ _ _ _ _ works
  dsimp only at built
  obtain ⟨x, record, is⟩ := built_is _ _ _ _ _ built
  have len : (fr.map fieldName).length = fr.length := by simp
  have := record_intro (fr.map fieldName) _ none env vs (by simp [held.1]) (fun i f got y at' => by
    rw [List.getElem?_map, Option.map_eq_some_iff] at got
    obtain ⟨field, here, rfl⟩ := got
    obtain ⟨a, isA, look⟩ := held.2 i field here
    have small : i < fr.length := (List.getElem?_eq_some_iff.mp here).1
    have := fieldAt_is _ _ _ _ _ _ at'
    have mem : (.«TFieldValue» (fieldName field) (dottedExpr line n field) : Written) ∈
        List.zipWith .«TFieldValue» (fr.map fieldName) (fr.map (dottedExpr line n)) := by
      rw [List.zipWith_map, List.zipWith_self]
      exact List.mem_map.mpr ⟨field, List.mem_of_getElem? here, rfl⟩
    have names : (List.zipWith .«TFieldValue» (fr.map fieldName) (fr.map (dottedExpr line n))).map writtenName
        = fr.map fieldName := by
      rw [List.zipWith_map, List.zipWith_self, List.map_map]
      rfl
    have found := find_named _ (by rw [names]; exact once) _ mem
    rw [show writtenName (.«TFieldValue» (fieldName field) (dottedExpr line n field)) = fieldName field from rfl]
      at found
    rw [found] at this
    have ex : writtenValue (.«TFieldValue» (fieldName field) (dottedExpr line n field) : Written)
        = localAt line (match field with | .«Field» _ k => k) (dotted n (fieldName field)) := by
      cases field; rfl
    dsimp only at this
    rw [ex] at this
    have := atomOf_local _ _ _ _ _ this
    rw [look] at this
    rw [isA]; exact this) 0 x record
  rw [is, this]; rfl

/-! The source: what one step gives. -/

def atomKind : «shapes».«Type» := .«TCon» (text "atom") []

def valueExpr : Step → TE
  | .«Writes» _ fields written base _ =>
    recordAt 1 (.«TRecord» fields) (base.map (localAt 1 atomKind)) written (fields.map fieldName)
  | .«Reads» _ record offset =>
    «typed».«TExpr».«TExpr» 1 atomKind none («typed».«TNode».«TField» (localAt 1 atomKind record) offset)

def letOf (s : Step) : TS := .«TLet» 1 (stepName s) (valueExpr s) false false

theorem local_is (n : Text) : «claims».«local» n = pure (localAt 1 atomKind n) := by
  simp [«claims».«local», localAt, atomKind]

theorem asLet_is (s : Step) : «claims».«asLet» s = pure (letOf s) := by
  cases s with
  | «Writes» name fields written base p =>
    unfold «claims».«asLet»
    cases base <;>
      simp [local_is, map_is _ _ nameOf_is, letOf, stepName, valueExpr, recordAt]
  | «Reads» name record offset =>
    unfold «claims».«asLet»
    simp [local_is, letOf, stepName, valueExpr, atomKind]

/-- How the environment of the rewritten body stands for the source's. -/
def Stands (records : Records) (env env' : Env) : Prop :=
  ∀ n, Plain n →
    (records.get n = none → look2 env' n = look2 env n) ∧
    (∀ fr, records.get n = some fr → ∀ v, look2 env n = some v →
      ∃ vs, v = .«Fields» vs ∧ Held' env' n fr vs ∧ (∀ f ∈ fr, Plain (fieldName f)) ∧ (fr.map fieldName).Nodup)

theorem atom_unsplit (records : Records) (env env' : Env) (inv : Stands records env env') (n : Text) (plainName : Plain n)
    (a : Text) (is : look2 env n = some (.«Atom» a)) : records.get n = none ∧ look2 env' n = some (.«Atom» a) := by
  cases e : records.get n with
  | none => exact ⟨rfl, ((inv n plainName).1 e).trans is⟩
  | some fr =>
    obtain ⟨vs, c, _⟩ := (inv n plainName).2 fr e _ is
    cases c

/-- A field of a record written out, in the source. -/
def FieldIs (written : List Written) (base : Option Text) (env : Env) (i : Nat) (f : Field) (a : Text) : Prop :=
  match written.find? (fun w => writtenName w == fieldName f) with
  | some w => ∃ line kind src, writtenValue w = localAt line kind src ∧ Plain src ∧ look2 env src = some (.«Atom» a)
  | none => ∃ b bs, base = some b ∧ look2 env b = some (.«Fields» bs) ∧ bs[i]? = some a

theorem source_writes (name : Text) (fields : List Field) (written : List Written) (base : Option Text) (p : Bool)
    (env : Env) (v : Value) (labelsOnce : (fields.map fieldName).Nodup)
    (writtenOnce : (written.map writtenName).Nodup)
    (into : ∀ w ∈ written, writtenName w ∈ fields.map fieldName ∧ localValue w)
    (h : «claims».«eval» (valueExpr (.«Writes» name fields written base p)) env = some (.ok (some v))) :
    ∃ vs, v = .«Fields» vs ∧ vs.length = fields.length
      ∧ (∀ i f, fields[i]? = some f → ∃ a, vs[i]? = some a ∧ FieldIs written base env i f a)
      ∧ (∀ b, base = some b → ∃ bs, look2 env b = some (.«Fields» bs))
      ∧ (∀ w ∈ written, ∃ line kind src a,
          writtenValue w = localAt line kind src ∧ Plain src ∧ look2 env src = some (.«Atom» a)) := by
  have looked := eval_record _ _ _ _ _ _ _ h
  have key : ∃ based : Option (List Text), «claims».«built» (fields.map fieldName) written based env = some (.ok (some v))
      ∧ (∀ b, base = some b → ∃ bs, based = some bs ∧ look2 env b = some (.«Fields» bs))
      ∧ (base = none → based = none) := by
    cases base with
    | none => exact ⟨none, looked, fun b c => by (cases c), fun _ => rfl⟩
    | some b =>
      simp only [Option.map_some] at looked
      obtain ⟨found, got, rest⟩ := looked
      have found_is := eval_local _ _ _ _ _ got
      cases found with
      | none => cases rest
      | some one =>
        cases one with
        | «Atom» a => cases rest
        | «Fields» bs =>
          refine ⟨some bs, rest, fun b' c => ?_, fun c => by (cases c)⟩
          cases c
          exact ⟨bs, rfl, found_is.symm⟩
  obtain ⟨based, built, isBase, noBase⟩ := key
  obtain ⟨x, record, is⟩ := built_is _ _ _ _ _ built
  cases x with
  | none => cases is
  | some vs =>
    simp only [Option.map_some, Option.some.injEq] at is
    obtain ⟨len, each⟩ := record_elim (fields.map fieldName) written based env 0 vs record
    simp only [List.length_map, Nat.sub_zero, Nat.zero_add] at len each
    have value : ∀ (i : Nat) (f : Field), fields[i]? = some f → ∃ a, vs[i]? = some a ∧
        «claims».«fieldAt» (fieldName f) written based env (i : Int) = some (.ok (some a)) := fun i f got =>
      each i (fieldName f) (by rw [List.getElem?_map, got]; rfl)
    have atoms : ∀ w ∈ written, ∀ (i : Nat) (f : Field), fields[i]? = some f → writtenName w = fieldName f →
        ∀ a, «claims».«fieldAt» (fieldName f) written based env (i : Int) = some (.ok (some a)) →
          ∃ line kind src, writtenValue w = localAt line kind src ∧ Plain src ∧ look2 env src = some (.«Atom» a) := by
      intro w mem i f got named a at'
      have := fieldAt_is _ _ _ _ _ _ at'
      have found := find_named _ writtenOnce _ mem
      rw [named] at found
      rw [found] at this
      dsimp only at this
      obtain ⟨l, k, src, ex, plainSrc⟩ := (into w mem).2
      rw [ex] at this
      have := atomOf_local _ _ _ _ _ this
      refine ⟨l, k, src, ex, plainSrc, ?_⟩
      cases e : look2 env src with
      | none => rw [e] at this; cases this
      | some one =>
        rw [e] at this
        cases one with
        | «Atom» b => simp only [Option.some.injEq] at this; rw [this]
        | «Fields» _ => cases this
    refine ⟨vs, is, len, fun i f got => ?_, fun b c => ?_, fun w mem => ?_⟩
    · obtain ⟨a, isA, at'⟩ := value i f got
      refine ⟨a, isA, ?_⟩
      unfold FieldIs
      cases e : written.find? (fun w => writtenName w == fieldName f) with
      | some w =>
        have mem := List.mem_of_find?_eq_some e
        have named : writtenName w = fieldName f := by simpa using List.find?_some e
        exact atoms w mem i f got named a at'
      | none =>
        have := fieldAt_is _ _ _ _ _ _ at'
        rw [e] at this
        dsimp only at this ⊢
        cases base with
        | none => rw [noBase rfl] at this; cases this
        | some b =>
          obtain ⟨bs, isBs, looks⟩ := isBase b rfl
          rw [isBs] at this
          exact ⟨b, bs, rfl, looks, this.symm⟩
    · obtain ⟨bs, _, looks⟩ := isBase b c
      exact ⟨bs, looks⟩
    · obtain ⟨field, there, named⟩ := List.mem_map.mp (into w mem).1
      obtain ⟨i, small, isField⟩ := List.mem_iff_getElem.mp there
      have got : fields[i]? = some field := by rw [List.getElem?_eq_getElem small, isField]
      obtain ⟨a, _, at'⟩ := value i field got
      obtain ⟨l, k, src, q⟩ := atoms w mem i field got named.symm a at'
      exact ⟨l, k, src, a, q⟩

/-! Keeping the two environments in step. -/

def Marked (n : Text) : Prop := (35 : UInt8) ∈ n

theorem marked_not_plain (n : Text) (h : Marked n) : ¬ Plain n := fun p => p.1 h

theorem not_marked_dotted (n f : Text) (hn : Plain n) (hf : Plain f) : ¬ Marked (dotted n f) := by
  unfold Marked dotted
  rw [dot]
  simp [hn.1, hf.1]

/-- Binding names a step owns leaves every other name standing for what it did. -/
theorem inv_extend (records : Records) (env env' extra : Env) (x : Text) (v : Value)
    (inv : Stands records env env') (plainX : Plain x)
    (owned : ∀ b ∈ extra, Marked b.«name» ∨ (∃ f, b.«name» = dotted x f) ∨ (b.«name» = x ∧ records.get x = none))
    (mine : ∀ fr, records.get x = some fr →
      ∃ vs, v = .«Fields» vs ∧ Held' (env' ++ extra) x fr vs ∧ (∀ f ∈ fr, Plain (fieldName f))
        ∧ (fr.map fieldName).Nodup)
    (plainly : records.get x = none → look2 (env' ++ extra) x = some v) :
    Stands records (env ++ [⟨v, x⟩]) (env' ++ extra) := by
  intro n plainN
  by_cases same : x = n
  · subst same
    refine ⟨fun free => ?_, fun fr is w looked => ?_⟩
    · rw [plainly free, look2_snoc, if_pos rfl]
    · rw [look2_snoc, if_pos rfl] at looked
      cases looked
      exact mine fr is
  · have past : records.get n = none → look2 (env' ++ extra) n = look2 env' n := by
      intro free
      refine look2_past _ _ _ (fun b mem c => ?_)
      rcases owned b mem with m | ⟨f, d⟩ | ⟨d, _⟩
      · exact marked_not_plain _ m (c ▸ plainN)
      · exact dotted_not_plain x f (d ▸ c ▸ plainN)
      · exact same (d ▸ c)
    refine ⟨fun free => ?_, fun fr is w looked => ?_⟩
    · rw [past free, look2_snoc, if_neg same]; exact (inv n plainN).1 free
    · rw [look2_snoc, if_neg same] at looked
      obtain ⟨vs, isFields, held, labels, once⟩ := (inv n plainN).2 fr is w looked
      refine ⟨vs, isFields, ⟨held.1, fun i f got => ?_⟩, labels, once⟩
      obtain ⟨a, isA, at'⟩ := held.2 i f got
      refine ⟨a, isA, ?_⟩
      rw [look2_past]; exact at'
      intro b mem c
      have plainF := labels f (List.mem_of_getElem? got)
      rcases owned b mem with m | ⟨g, d⟩ | ⟨d, _⟩
      · exact not_marked_dotted n (fieldName f) plainN plainF (c ▸ m)
      · have := dotted_inj x n g (fieldName f) plainX plainN (d ▸ c)
        exact same this.1
      · exact dotted_not_plain n (fieldName f) (c ▸ d ▸ plainX)

/-- Lets whose values do not look at the names the run binds. -/
theorem runs_lets (line : Int) (binds : List (Text × TE × Value)) : ∀ (env : Env),
    (∀ b ∈ binds, ∀ extra : Env, (∀ e ∈ extra, e.«name» ∈ binds.map (·.1)) → ∀ r,
      «claims».«eval» b.2.1 (env ++ extra) = some (.ok r) → r = some b.2.2) →
    Runs (binds.map (fun b => .«TLet» line b.1 b.2.1 false false)) env (env ++ binds.map (fun b => ⟨b.2.2, b.1⟩)) := by
  induction binds with
  | nil => intro env _; simpa using Runs.nil env
  | cons a rest ih =>
    intro env works
    have first : ∀ r, «claims».«eval» a.2.1 env = some (.ok r) → r = some a.2.2 := by
      intro r h
      exact works a List.mem_cons_self [] (by simp) r (by simpa using h)
    have later := ih (env ++ [⟨a.2.2, a.1⟩]) (fun b mem extra names r h => by
      refine works b (List.mem_cons_of_mem _ mem) (⟨a.2.2, a.1⟩ :: extra) (fun e m => ?_) r (by simpa using h)
      rcases List.mem_cons.mp m with rfl | m
      · simp
      · exact List.mem_cons_of_mem _ (names e m))
    simp only [List.map_cons]
    refine .cons first ?_
    simpa using later

/-- A name is found among bindings whose names are all different. -/
theorem look2_among (env extra : Env) (once : (extra.map (·.«name»)).Nodup) (b : Binding) (mem : b ∈ extra) :
    look2 (env ++ extra) b.«name» = some b.«held» := by
  induction extra generalizing env with
  | nil => cases mem
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at once
    have e : env ++ a :: rest = (env ++ [a]) ++ rest := by simp
    rw [e]
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [look2_past]
      · cases b; rw [look2_snoc]; simp
      · exact fun c m d => once.1 (d ▸ List.mem_map.mpr ⟨c, m, rfl⟩)
    · exact ih _ once.2 mem

/-! A step that writes a record which is held in parts. -/

/-- The name the whole of a base is read into. -/
def temp (number : Int) : Text := text "#s" ++ ofInt number

theorem part_is (number : Int) (f : Text) : part number f = temp number ++ (46 :: f) := by
  unfold part temp
  rw [dot]; simp

theorem marked_temp (number : Int) : Marked (temp number) := by
  unfold Marked temp; rw [hash]; simp

theorem marked_part (number : Int) (f : Text) : Marked (part number f) := by
  rw [part_is]
  exact List.mem_append_left _ (marked_temp number)

theorem bytes_loop (b : ByteArray) : ∀ (n i : Nat) (r : List UInt8), b.size - i = n →
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i r h
    rw [ByteArray.toList.loop]
    have : ¬ i < b.size := by omega
    have len : b.data.toList.length ≤ i := by
      have : b.data.toList.length = b.size := by rw [Array.length_toList]; rfl
      omega
    rw [if_neg this, List.drop_eq_nil_of_le len, List.append_nil]
  | succ n ih =>
    intro i r h
    rw [ByteArray.toList.loop]
    have small : i < b.size := by omega
    have len : i < b.data.toList.length := by
      have : b.data.toList.length = b.size := by rw [Array.length_toList]; rfl
      omega
    rw [if_pos small, ih (i + 1) _ (by omega), List.drop_eq_getElem_cons len]
    have : b.get! i = b.data.toList[i] := by
      cases b with
      | mk d =>
        have : i < d.size := by simpa using len
        simp [ByteArray.get!, this]
    rw [this]; simp

/-- A number written out has no dot in it. -/
theorem no_dot (n : Int) : (46 : UInt8) ∉ ofInt n := by
  unfold ofInt text
  have digits : ∀ m : Nat, ∀ c ∈ Nat.toDigits 10 m, c.isDigit = true := fun m c h =>
    Nat.isDigit_of_mem_toDigits (by omega) (by omega) h
  have chars : ∃ l : List Char, toString n = String.ofList l ∧ ∀ c ∈ l, c.isDigit = true ∨ c = '-' := by
    cases n with
    | ofNat m =>
      exact ⟨Nat.toDigits 10 m, by rw [Int.toString_eq_repr]; exact Nat.repr_eq_ofList_toDigits,
        fun c h => .inl (digits m c h)⟩
    | negSucc m =>
      refine ⟨'-' :: Nat.toDigits 10 (m + 1), ?_, fun c h => ?_⟩
      · rw [Int.toString_eq_repr]
        show "-" ++ Nat.repr (m + 1) = _
        rw [Nat.repr_eq_ofList_toDigits]
        simp [← String.toList_inj]
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr rfl
        · exact .inl (digits _ c h)
  obtain ⟨l, is, each⟩ := chars
  rw [is, String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  unfold ByteArray.toList
  rw [bytes_loop _ _ 0 [] rfl]
  simp only [List.reverse_nil, List.nil_append, List.drop_zero, List.utf8Encode]
  intro mem
  obtain ⟨c, inL, inC⟩ := List.mem_flatMap.mp (by simpa using mem)
  have small : c.val.toNat < 128 ∧ c.val.toNat ≠ 46 := by
    rcases each c inL with d | rfl
    · simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at d
      have lo : (48 : Nat) ≤ c.val.toNat := UInt32.le_iff_toNat_le.mp d.1
      have hi : c.val.toNat ≤ 57 := UInt32.le_iff_toNat_le.mp d.2
      omega
    · decide
  have one : c.utf8Size = 1 := by
    rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
    have : (127 : UInt32).toNat = 127 := rfl
    omega
  rw [String.utf8EncodeChar_eq_singleton one, List.mem_singleton] at inC
  have := congrArg UInt8.toNat inC
  rw [UInt32.toNat_toUInt8] at this
  have : (46 : UInt8).toNat = 46 := rfl
  omega

theorem part_ne_temp (number other : Int) (f : Text) : part number f ≠ temp other := by
  intro h
  refine no_dot other ?_
  have mem : (46 : UInt8) ∈ temp other := by rw [← h, part_is]; simp
  unfold temp at mem
  rw [hash] at mem
  simpa using mem

theorem part_inj (number : Int) (f g : Text) (h : part number f = part number g) : f = g := by
  rw [part_is, part_is] at h
  exact (List.cons.inj (List.append_cancel_left h)).2

theorem dotted_ne (number : Int) (x f : Text) (hx : Plain x) (hf : Plain f) (n : Text) (m : Marked n) :
    dotted x f ≠ n := fun h => not_marked_dotted x f hx hf (h ▸ m)

theorem letFields_ok (line : Int) (x : Text) (fields : List Field) (values : List TE)
    (same : values.length = fields.length) : ∀ (n : Nat) (done out : List TS),
      «split».«letFields» done line x fields values (n : Int) = some (.ok out) →
        out = done ++ List.zipWith (fun f v => .«TLet» line (dotted x (fieldName f)) v false false)
          (fields.drop n) (values.drop n) := by
  intro n
  induction m : fields.length - n generalizing n with
  | zero =>
    intro done out h
    have high : (n : Int) ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«letFields».eq_def] at h
    simp [high, pure_ok] at h
    rw [List.drop_eq_nil_of_le (show fields.length ≤ n by omega)]
    simp [h]
  | succ m more =>
    intro done out h
    have s1 : n < fields.length := by omega
    have s2 : n < values.length := by omega
    have high : ¬ (n : Int) ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have field : Trellis.index fields (n : Int) = some (.ok fields[n]) := index_of _ _ _ (List.getElem?_eq_getElem s1)
    have value : Trellis.index values (n : Int) = some (.ok values[n]) := index_of _ _ _ (List.getElem?_eq_getElem s2)
    rw [List.drop_eq_getElem_cons s1, List.drop_eq_getElem_cons s2, List.zipWith_cons_cons]
    generalize fields[n] = one at field ⊢
    generalize values[n] = v at value ⊢
    cases one with
    | «Field» name kind =>
      rw [«split».«letFields».eq_def] at h
      simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure] at h
      obtain ⟨one, got, h⟩ := (bind_ok _ _ _).mp h
      rw [field] at got
      cases got
      dsimp only at h
      obtain ⟨other, got, h⟩ := (bind_ok _ _ _).mp h
      rw [value] at got
      cases got
      obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
      have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
      subst this
      rw [more (n + 1) (by omega) _ _ h, List.append_assoc]
      simp only [List.singleton_append, dotted, fieldName]

def readOf (line : Int) (whole : TE) : Field × Nat → TE
  | (.«Field» _ kind, i) => «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TField» whole (i : Int))

theorem fieldsRead_ok (line : Int) (kind : «shapes».«Type») (node : «typed».«TNode») (c : Option «typed».«Coercion»)
    (fields : List Field) : ∀ (n : Nat) (done out : List TE),
      «split».«fieldsRead» («typed».«TExpr».«TExpr» line kind c node) fields (n : Int) done = some (.ok out) →
        out = done ++ ((fields.drop n).zipIdx n).map
          (readOf line («typed».«TExpr».«TExpr» line kind c node)) := by
  intro n
  induction m : fields.length - n generalizing n with
  | zero =>
    intro done out h
    have high : (n : Int) ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«fieldsRead».eq_def] at h
    simp [high, pure_ok] at h
    rw [List.drop_eq_nil_of_le (show fields.length ≤ n by omega)]
    simp [h]
  | succ m more =>
    intro done out h
    have s1 : n < fields.length := by omega
    have high : ¬ (n : Int) ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«fieldsRead».eq_def] at h
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of fields n _ (List.getElem?_eq_getElem s1), ok_bind] at h
    rw [List.drop_eq_getElem_cons s1, List.zipIdx_cons, List.map_cons]
    cases e : fields[n] with
    | «Field» name k =>
      rw [e] at h
      dsimp only at h
      obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
      have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
      subst this
      rw [more (n + 1) (by omega) _ _ h, List.append_assoc]
      rfl

theorem map_on {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → m β) (g : α → β)
    (list : List α) (same : ∀ a ∈ list, f a = pure (g a)) : Trellis.map (m := m) list f = pure (list.map g) := by
  show list.mapM f = _
  induction list with
  | nil => rfl
  | cons a rest ih =>
    rw [List.mapM_cons, same a List.mem_cons_self, pure_bind,
      ih (fun b m => same b (List.mem_cons_of_mem _ m)), pure_bind]
    rfl

abbrev Temp := Text × TE × Value

def asWritten (a : Temp) : Written := .«TFieldValue» a.1 a.2.1

/-- The names the rest of a step binds after a base has been taken apart. -/
def Later (number : Int) (x : Text) (later : Env) : Prop :=
  ∀ e ∈ later, (∃ f, e.«name» = part number f) ∨ (∃ f, Plain f ∧ e.«name» = dotted x f)

theorem base_apart (records : Records) (env env' : Env) (stands : Stands records env env') (number : Int)
    (x b : Text) (plainX : Plain x) (plainB : Plain b) (differ : x ≠ b) (fields : List Field) (bs : List Text)
    (labels : ∀ f ∈ fields, Plain (fieldName f))
    (looks : look2 env b = some (.«Fields» bs))
    (same : ∀ fr, records.get b = some fr → fr.map fieldName = fields.map fieldName)
    (parts : «record bindings values» (List Written) (List TE)) (s t : σ)
    (h : «split».«apart» S T (thePlan records) (localAt 1 atomKind b) fields s = some (.ok parts, t)) :
    ∃ temps : List Temp, parts.bindings = temps.map asWritten
      ∧ (∀ a ∈ temps, (∃ m, a.1 = temp m) ∧ a.2.1 = localAt 1 atomKind b ∧ a.2.2 = .«Fields» bs
          ∧ look2 env' b = some (.«Fields» bs))
      ∧ temps.length ≤ 1
      ∧ parts.values.length = fields.length
      ∧ ∀ (before later : Env), (∀ e ∈ before, ∃ f, e.«name» = part number f) → Later number x later →
          ∀ (i : Nat) value a, parts.values[i]? = some value → bs[i]? = some a → ∀ r,
            «claims».«eval» value (env' ++ before ++ temps.map (fun a => ⟨a.2.2, a.1⟩) ++ later) = some (.ok r) →
              r = some (.«Atom» a) := by
  have held : look2 env' b = some (.«Fields» bs) ∨ records.get b ≠ none := by
    cases e : records.get b with
    | none => exact .inl (((stands b plainB).1 e).trans looks)
    | some _ => exact .inr (by simp)
  unfold localAt at h
  rw [«split».«apart»] at h
  try dsimp only at h
  have recs : (thePlan records).records = records := rfl
  simp only [meant_is, pure_bind, recs] at h
  cases e : records.get b with
  | some fr =>
    rw [e] at h
    dsimp only at h
    obtain ⟨names, _, got, h⟩ := then_ok h
    cases h
    have names_are := fieldNames_ok _ _ _ 0 [] _ (by omega) (lifted_ok got)
    simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at names_are
    obtain ⟨vs, isFields, heldB, frPlain, _⟩ := (stands b plainB).2 fr e _ looks
    cases isFields
    have same' := same fr e
    have len : fr.length = fields.length := by simpa using congrArg List.length same'
    refine ⟨[], rfl, by simp, by simp, by simp [names_are], ?_⟩
    intro before later allParts isLater i value a at' atom r works
    simp only [List.map_nil, List.append_nil] at works
    dsimp only at at'
    rw [names_are, List.getElem?_map, Option.map_eq_some_iff] at at'
    obtain ⟨field, there, rfl⟩ := at'
    have small : i < fields.length := (List.getElem?_eq_some_iff.mp there).1
    have inFr : i < fr.length := by omega
    obtain ⟨a', isA, lookA⟩ := heldB.2 i fr[i] (List.getElem?_eq_getElem inFr)
    rw [atom] at isA
    cases isA
    have nameSame : fieldName fr[i] = fieldName field := by
      have := congrArg (fun l => l[i]?) same'
      simp only [List.getElem?_map, List.getElem?_eq_getElem inFr, there, Option.map_some,
        Option.some.injEq] at this
      exact this
    have plainF := labels field (List.mem_of_getElem? there)
    cases field with
    | «Field» f kind =>
      have := eval_local _ _ _ _ _ works
      rw [this, look2_past, look2_past]
      · rw [nameSame] at lookA; exact lookA
      · intro c m d
        obtain ⟨g, isPart⟩ := allParts c m
        exact dotted_ne number b f plainB plainF _ (marked_part number g) (d.symm.trans isPart)
      · intro c m d
        rcases isLater c m with ⟨g, isPart⟩ | ⟨g, _, isDot⟩
        · exact dotted_ne number b f plainB plainF _ (marked_part number g) (d.symm.trans isPart)
        · have := dotted_inj b x f g plainB plainX (d.symm.trans isDot)
          exact differ this.1.symm
  | none =>
    rw [e] at h
    dsimp only at h
    have got := h
    rw [«split».«readFrom»] at got
    obtain ⟨n, v, hn, got⟩ := then_ok got
    have stays := local_stays S T records 1 atomKind b e false false
    unfold localAt at stays
    rw [stays] at got
    simp only [pure_bind] at got
    obtain ⟨values, _, read, got⟩ := then_ok got
    cases got
    have values_are := fieldsRead_ok _ _ _ _ _ 0 [] _ (lifted_ok read)
    simp only [List.drop_zero, List.nil_append] at values_are
    have looks' : look2 env' b = some (.«Fields» bs) := by
      rcases held with h | h
      · exact h
      · exact absurd e h
    refine ⟨[(temp n, localAt 1 atomKind b, .«Fields» bs)], rfl,
      fun a m => by rw [List.mem_singleton] at m; subst m; exact ⟨⟨n, rfl⟩, rfl, rfl, looks'⟩, by simp, by simp [values_are], ?_⟩
    intro before later allParts isLater i value a at' atom r works
    dsimp only at at'
    rw [values_are, List.getElem?_map, Option.map_eq_some_iff] at at'
    obtain ⟨⟨field, j⟩, there, rfl⟩ := at'
    rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at there
    obtain ⟨field', there, pair⟩ := there
    cases pair
    cases field with
    | «Field» f kind =>
      simp only [readOf, Nat.zero_add] at works
      have whole := eval_field _ _ _ _ _ _ _ _ works
      have found : look2 (env' ++ before ++ [⟨.«Fields» bs, temp n⟩] ++ later) (temp n) = some (.«Fields» bs) := by
        rw [look2_past, look2_snoc, if_pos rfl]
        intro c m d
        rcases isLater c m with ⟨g, isPart⟩ | ⟨g, plainG, isDot⟩
        · exact part_ne_temp number n g (isPart.symm.trans d)
        · exact dotted_ne n x g plainX plainG _ (marked_temp n) (isDot.symm.trans d)
      simp only [List.map_cons, List.map_nil] at whole
      rw [show text "#s" ++ ofInt n = temp n from rfl, found] at whole
      rw [whole]
      simp [fieldOfValue, atom]

theorem asStatement_is (line : Int) (w : Written) :
    «split».«asStatement» line w = pure (.«TLet» line (writtenName w) (writtenValue w) false false) := by
  cases w; simp [«split».«asStatement», writtenName, writtenValue]

theorem split_step (records : Records) (env env' : Env) (stands : Stands records env env')
    (x : Text) (plainX : Plain x) (freshX : x ∉ env.map (·.«name»))
    (fields : List Field) (written : List Written) (base : Option Text) (p : Bool)
    (into' : records.get x = some fields)
    (labels : ∀ f ∈ fields, Plain (fieldName f)) (labelsOnce : (fields.map fieldName).Nodup)
    (writtenOnce : (written.map writtenName).Nodup)
    (into : ∀ w ∈ written, writtenName w ∈ fields.map fieldName ∧ localValue w)
    (plainBase : ∀ b, base = some b → b ∈ env.map (·.«name») → Plain b)
    (same : ∀ b, base = some b → b ∈ env.map (·.«name») → ∀ fr, records.get b = some fr →
      fr.map fieldName = fields.map fieldName)
    (v : Value) (source : «claims».«eval» (valueExpr (.«Writes» x fields written base p)) env = some (.ok (some v)))
    (done out : List TS) (s t : σ)
    (h : «split».«boundApart» S T (thePlan records) done 1 x
      (valueExpr (.«Writes» x fields written base p)) fields s = some (.ok out, t)) :
    ∃ lets extra, out = done ++ lets ∧ Runs lets env' (env' ++ extra)
      ∧ Stands records (env ++ [⟨v, x⟩]) (env' ++ extra) := by
  obtain ⟨vs, isFields, vlen, fieldsAre, baseIs, writtenAtoms⟩ :=
    source_writes x fields written base p env v labelsOnce writtenOnce into source
  unfold «split».«boundApart» at h
  obtain ⟨_, _, _, h⟩ := then_ok h
  try simp only [pure_bind] at h
  obtain ⟨parts, _, apart, h⟩ := then_ok h
  try simp only [pure_bind] at h
  rw [map_on (m := E σ ε) _ (fun w => (.«TLet» 1 (writtenName w) (writtenValue w) false false : TS)) _
    (fun w _ => by rw [asStatement_is, lifted_pure]), pure_bind] at h
  have letted := lifted_ok h
  -- what the values written hold
  let holds : Written → Value := fun w => match writtenValue w with
    | .«TExpr» _ _ _ (.«TLocal» src) => (look2 env src).getD (.«Atom» [])
    | _ => .«Atom» []
  have written_is : ∀ w ∈ written, ∃ line kind src a, writtenValue w = localAt line kind src ∧ Plain src
      ∧ look2 env src = some (.«Atom» a) ∧ records.get src = none ∧ look2 env' src = some (.«Atom» a)
      ∧ holds w = .«Atom» a := by
    intro w mem
    obtain ⟨l, k, src, a, ex, plainSrc, looks⟩ := writtenAtoms w mem
    obtain ⟨free, looks'⟩ := atom_unsplit records env env' stands src plainSrc a looks
    refine ⟨l, k, src, a, ex, plainSrc, looks, free, looks', ?_⟩
    show (match writtenValue w with
      | .«TExpr» _ _ _ (.«TLocal» src) => (look2 env src).getD (.«Atom» [])
      | _ => .«Atom» []) = _
    rw [ex]
    simp [localAt, looks]
  have plains : ∀ w ∈ written, _root_.plain records w := by
    intro w mem
    obtain ⟨l, k, src, a, ex, _, _, free, _⟩ := written_is w mem
    exact ⟨l, k, src, ex, free⟩
  -- what apart gave
  have shape : ∃ (number : Int) (temps : List Temp) (based : List TE),
      parts.bindings = written.map (bound number) ++ temps.map asWritten
      ∧ (∀ a ∈ temps, (∃ m, a.1 = temp m) ∧ (∃ b, Plain b ∧ a.2.1 = localAt 1 atomKind b
          ∧ look2 env' b = some a.2.2))
      ∧ temps.length ≤ 1
      ∧ «split».«picked» fields (written.map (bound number)) number 1 based 0 [] = some (.ok parts.values)
      ∧ (∀ (before later : Env), (∀ e ∈ before, ∃ f, e.«name» = part number f) → Later number x later →
          ∀ (i : Nat) value a b bs, base = some b → look2 env b = some (.«Fields» bs) →
            based[i]? = some value → bs[i]? = some a → ∀ r,
              «claims».«eval» value (env' ++ before ++ temps.map (fun a => ⟨a.2.2, a.1⟩) ++ later) = some (.ok r) →
                r = some (.«Atom» a)) := by
    unfold valueExpr recordAt at apart
    rw [«split».«apart»] at apart
    try dsimp only at apart
    obtain ⟨n, _, hn, apart⟩ := then_ok apart
    try simp only [pure_bind] at apart
    cases base with
    | none =>
      simp only [Option.map_none] at apart
      obtain ⟨given, _, hg, apart⟩ := then_ok apart
      obtain ⟨values, _, hv, apart⟩ := then_ok apart
      cases apart
      have := held_ok _ _ _ _ _ 0 [] _ _ _ plains (by omega) hg
      simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at this
      subst this
      exact ⟨n, [], [], by simp, by simp, by simp, lifted_ok hv,
        fun _ _ _ _ _ _ _ _ _ c => by (cases c)⟩
    | some b =>
      simp only [Option.map_some] at apart
      have named : «split».«isName» (localAt 1 atomKind b) = pure true := by simp [«split».«isName», localAt]
      obtain ⟨is, _, his, apart⟩ := then_ok apart
      rw [named] at his
      have : is = true := by cases his; rfl
      subst this
      simp only [if_true] at apart
      obtain ⟨given, _, hg, apart⟩ := then_ok apart
      obtain ⟨based, _, hb, apart⟩ := then_ok apart
      obtain ⟨values, _, hv, apart⟩ := then_ok apart
      cases apart
      have := held_ok _ _ _ _ _ 0 [] _ _ _ plains (by omega) hg
      simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at this
      subst this
      obtain ⟨bs, looks⟩ := baseIs b rfl
      have inEnv := look2_mem _ _ _ looks
      have plainB := plainBase b rfl inEnv
      have other : x ≠ b := fun c => freshX (c ▸ inEnv)
      obtain ⟨temps, bindings, tempsAre, few, _, each⟩ := base_apart S T records env env' stands n x b plainX
        plainB other fields bs labels looks (same b rfl inEnv) _ _ _ hb
      refine ⟨n, temps, based.values, by simp [bindings], fun a mem => ?_, few, lifted_ok hv, ?_⟩
      · obtain ⟨name, value, held, look⟩ := tempsAre a mem
        exact ⟨name, b, plainB, value, held ▸ look⟩
      · intro before later parts' isLater i value a b' bs' isB looks' atV atB' r works
        cases isB
        rw [looks] at looks'
        cases looks'
        exact each before later parts' isLater i value a atV atB' r works
  obtain ⟨number, temps, based, bindings, tempsAre, few, picked, fromBase⟩ := shape
  obtain ⟨rest, values_are, rlen, each⟩ := picked_ok _ _ _ _ _ 0 [] _ (by omega) picked
  simp only [List.nil_append, Int.toNat_zero, Nat.zero_add, Nat.sub_zero] at values_are rlen each
  subst values_are
  have lets_are := letFields_ok 1 x fields parts.values rlen 0 _ _ letted
  simp only [List.drop_zero] at lets_are
  -- the bindings run
  let given : List Temp := written.map (fun w => (part number (writtenName w), writtenValue w, holds w))
  let first := given ++ temps
  have first_names : ∀ e ∈ first, ¬ Plain e.1 := by
    intro e mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp mem
      exact marked_not_plain _ (marked_part number _)
    · obtain ⟨m, is⟩ := (tempsAre e mem).1
      rw [is]
      exact marked_not_plain _ (marked_temp m)
  have run1 := runs_lets 1 first env' (fun e mem extra names r works => by
    have past : ∀ n, Plain n → look2 (env' ++ extra) n = look2 env' n := by
      intro n plainN
      refine look2_past _ _ _ (fun c m d => ?_)
      obtain ⟨e', m', is⟩ := List.mem_map.mp (names c m)
      exact first_names e' m' (is ▸ d ▸ plainN)
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨w, inW, rfl⟩ := List.mem_map.mp mem
      obtain ⟨l, k, src, a, ex, plainSrc, _, _, looks', isHeld⟩ := written_is w inW
      dsimp only at works ⊢
      rw [ex] at works
      rw [eval_local _ _ _ _ _ works, past src plainSrc, looks', isHeld]
    · obtain ⟨_, b, plainB, value, look⟩ := tempsAre e mem
      rw [value] at works
      rw [eval_local _ _ _ _ _ works, past b plainB, look])
  -- each field, in the environment after them
  have each_value : ∀ (i : Nat) (f : Field), fields[i]? = some f → ∃ value a,
      parts.values[i]? = some value ∧ vs[i]? = some a ∧ ∀ later, Later number x later →
        (∀ e ∈ later, ∃ g, Plain g ∧ e.«name» = dotted x g) → ∀ r,
          «claims».«eval» value (env' ++ first.map (fun b => ⟨b.2.2, b.1⟩) ++ later) = some (.ok r) →
            r = some (.«Atom» a) := by
    intro i f got
    obtain ⟨a, isA, fieldIs⟩ := fieldsAre i f got
    obtain ⟨value, at', partIs⟩ := each i f got
    refine ⟨value, a, at', isA, fun later isLater dottedLater r works => ?_⟩
    have envSplit : first.map (fun b => (⟨b.2.2, b.1⟩ : Binding))
        = written.map (fun w => ⟨holds w, part number (writtenName w)⟩)
          ++ temps.map (fun a => ⟨a.2.2, a.1⟩) := by
      simp [first, given, Function.comp_def]
    rw [envSplit, ← List.append_assoc env'] at works
    have allParts : ∀ e ∈ written.map (fun w => (⟨holds w, part number (writtenName w)⟩ : Binding)),
        ∃ g, e.«name» = part number g := by
      intro e mem
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp mem
      exact ⟨_, rfl⟩
    cases field : f with
    | «Field» name kind =>
      rw [field] at partIs fieldIs got
      unfold PartIs at partIs
      dsimp only at partIs
      unfold FieldIs at fieldIs
      simp only [fieldName] at fieldIs
      cases found : written.find? (fun w => writtenName w == name) with
      | some w =>
        rw [found] at fieldIs
        obtain ⟨l, k, src, ex, plainSrc, looks⟩ := fieldIs
        have mem := List.mem_of_find?_eq_some found
        have isName : writtenName w = name := by simpa using List.find?_some found
        have given_here : (written.map (bound number)).any (fun c => writtenName c == part number name) = true := by
          rw [List.any_eq_true]
          refine ⟨bound number w, List.mem_map.mpr ⟨w, mem, rfl⟩, ?_⟩
          simp [bound, writtenName, ← isName]
          try (cases w; rfl)
        rw [if_pos given_here] at partIs
        subst partIs
        have isHeld : holds w = .«Atom» a := by
          obtain ⟨l', k', src', a', ex', _, looks'', _, _, isHeld⟩ := written_is w mem
          rw [ex] at ex'
          have : src = src' := by
            simp only [localAt] at ex'
            cases ex'; rfl
          subst this
          rw [looks] at looks''
          cases looks''
          exact isHeld
        have here : look2 (env' ++ written.map (fun w => ⟨holds w, part number (writtenName w)⟩)
            ++ temps.map (fun a => ⟨a.2.2, a.1⟩) ++ later) (part number name) = some (.«Atom» a) := by
          rw [look2_past, look2_past]
          · have once : ((written.map (fun w => (⟨holds w, part number (writtenName w)⟩ : Binding))).map
                (·.«name»)).Nodup := by
              have : (written.map (fun w => (⟨holds w, part number (writtenName w)⟩ : Binding))).map (·.«name»)
                  = (written.map writtenName).map (part number) := by
                simp [Function.comp_def]
              rw [this]
              exact List.Pairwise.map _ (fun _ _ ne c => ne (part_inj _ _ _ c)) writtenOnce
            have := look2_among env' _ once ⟨holds w, part number (writtenName w)⟩
              (List.mem_map.mpr ⟨w, mem, rfl⟩)
            simp only [isName] at this
            rw [this, isHeld]
          · intro c m d
            obtain ⟨t', m', rfl⟩ := List.mem_map.mp m
            obtain ⟨other, is⟩ := (tempsAre t' m').1
            exact part_ne_temp number other name (d.symm.trans is)
          · intro c m d
            obtain ⟨g, plainG, isDot⟩ := dottedLater c m
            exact dotted_ne number x g plainX plainG _ (marked_part number name) (isDot.symm.trans d)
        rw [eval_local _ _ _ _ _ works, here]
      | none =>
        rw [found] at fieldIs
        obtain ⟨b, bs, isB, looks, atB⟩ := fieldIs
        have not_given : ¬ (written.map (bound number)).any (fun c => writtenName c == part number name) = true := by
          rw [List.any_eq_true]
          rintro ⟨c, m, is⟩
          obtain ⟨w, inW, rfl⟩ := List.mem_map.mp m
          have : part number (writtenName w) = part number name := by
            cases w; simpa [bound, writtenName] using is
          have := part_inj _ _ _ this
          rw [List.find?_eq_none] at found
          exact found w inW (by simpa using this)
        rw [if_neg not_given] at partIs
        exact fromBase _ later allParts isLater i value a b bs isB looks partIs atB r works
  -- the fields run
  let second : List Temp := List.zipWith (fun f (p : TE × Text) => (dotted x (fieldName f), p.1, .«Atom» p.2))
    fields (parts.values.zip vs)
  have second_lets : second.map (fun b => (.«TLet» 1 b.1 b.2.1 false false : TS))
      = List.zipWith (fun f value => .«TLet» 1 (dotted x (fieldName f)) value false false) fields parts.values := by
    apply List.ext_getElem
    · simp [second, rlen, vlen]
    · intro i h1 h2
      simp [second]
  have second_env : second.map (fun b => (⟨b.2.2, b.1⟩ : Binding))
      = List.zipWith (fun f a => ⟨.«Atom» a, dotted x (fieldName f)⟩) fields vs := by
    apply List.ext_getElem
    · simp [second, rlen, vlen]
    · intro i h1 h2
      simp [second]
  have second_names : ∀ e ∈ second, ∃ f ∈ fields, e.1 = dotted x (fieldName f) := by
    intro e mem
    obtain ⟨i, small, is⟩ := List.mem_iff_getElem.mp mem
    have small' : i < fields.length := by
      simp [second] at small; omega
    refine ⟨fields[i], List.getElem_mem small', ?_⟩
    rw [← is]; simp [second]
  have run2 := runs_lets 1 second (env' ++ first.map (fun b => ⟨b.2.2, b.1⟩)) (fun e mem extra names r works => by
    obtain ⟨i, small, is⟩ := List.mem_iff_getElem.mp mem
    have small' : i < fields.length := by
      simp [second] at small; omega
    obtain ⟨value, a, at', isA, evals⟩ := each_value i fields[i] (List.getElem?_eq_getElem small')
    have e_is : e = (dotted x (fieldName fields[i]), value, .«Atom» a) := by
      rw [← is]
      obtain ⟨_, q1⟩ := List.getElem?_eq_some_iff.mp at'
      obtain ⟨_, q2⟩ := List.getElem?_eq_some_iff.mp isA
      simp [second, q1, q2]
    subst e_is
    have dottedExtra : ∀ c ∈ extra, ∃ g, Plain g ∧ c.«name» = dotted x g := by
      intro c m
      obtain ⟨e', m', is'⟩ := List.mem_map.mp (names c m)
      obtain ⟨f, inF, isDot⟩ := second_names e' m'
      exact ⟨fieldName f, labels f inF, is'.symm.trans isDot⟩
    exact evals extra (fun c m => .inr (dottedExtra c m)) dottedExtra r works)
  -- together
  refine ⟨first.map (fun b => .«TLet» 1 b.1 b.2.1 false false) ++ second.map (fun b => .«TLet» 1 b.1 b.2.1 false false),
    first.map (fun b => ⟨b.2.2, b.1⟩) ++ second.map (fun b => ⟨b.2.2, b.1⟩), ?_, ?_, ?_⟩
  · rw [lets_are, bindings, second_lets, List.append_assoc]
    congr 2
    simp [first, given, asWritten, bound, Function.comp_def]
    all_goals rfl
  · rw [← List.append_assoc]
    exact run1.append run2
  · subst isFields
    refine inv_extend records env env' _ x _ stands plainX (fun c mem => ?_) (fun fr isFr => ?_)
      (fun free => by rw [into'] at free; cases free)
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨e, m, rfl⟩ := List.mem_map.mp mem
        rcases List.mem_append.mp m with m | m
        · obtain ⟨w, _, rfl⟩ := List.mem_map.mp m
          exact .inl (marked_part number _)
        · obtain ⟨other, is⟩ := (tempsAre e m).1
          exact .inl (show Marked e.1 by rw [is]; exact marked_temp other)
      · obtain ⟨e, m, rfl⟩ := List.mem_map.mp mem
        obtain ⟨f, _, isDot⟩ := second_names e m
        exact .inr (.inl ⟨_, isDot⟩)
    · rw [into'] at isFr
      cases isFr
      refine ⟨vs, rfl, ⟨vlen, fun i f got => ?_⟩, labels, labelsOnce⟩
      obtain ⟨a, isA, _⟩ := fieldsAre i f got
      refine ⟨a, isA, ?_⟩
      rw [← List.append_assoc, second_env]
      have once : ((List.zipWith (fun f a => (⟨.«Atom» a, dotted x (fieldName f)⟩ : Binding)) fields vs).map
          (·.«name»)).Nodup := by
        have : (List.zipWith (fun f a => (⟨.«Atom» a, dotted x (fieldName f)⟩ : Binding)) fields vs).map (·.«name»)
            = (fields.map fieldName).map (dotted x) := by
          apply List.ext_getElem
          · simp [vlen]
          · intro i h1 h2
            simp
        rw [this]
        exact List.Pairwise.map _ (fun _ _ ne c => ne (dotted_inj _ _ _ _ plainX plainX c).2) labelsOnce
      have mem : (⟨.«Atom» a, dotted x (fieldName f)⟩ : Binding)
          ∈ List.zipWith (fun f a => (⟨.«Atom» a, dotted x (fieldName f)⟩ : Binding)) fields vs := by
        obtain ⟨s1, q1⟩ := List.getElem?_eq_some_iff.mp got
        obtain ⟨s2, q2⟩ := List.getElem?_eq_some_iff.mp isA
        refine List.mem_iff_getElem.mpr ⟨i, by simp; omega, ?_⟩
        simp [q1, q2]
      exact look2_among _ _ once _ mem

/-! A step that writes a record which is not held in parts. -/

theorem built_again (fields : List Field) (written : List Written) (base : Option Text) (env env' : Env)
    (vs : List Text) (vlen : vs.length = fields.length)
    (fieldsAre : ∀ i f, fields[i]? = some f → ∃ a, vs[i]? = some a ∧ FieldIs written base env i f a)
    (atoms : ∀ w ∈ written, ∀ line kind src, writtenValue w = localAt line kind src →
      look2 env' src = look2 env src)
    (based : Option (List Text))
    (baseIs : ∀ b bs, base = some b → look2 env b = some (.«Fields» bs) → based = some bs)
    (r : Option Value) (h : «claims».«built» (fields.map fieldName) written based env' = some (.ok r)) :
    r = some (.«Fields» vs) := by
  obtain ⟨x, record, is⟩ := built_is _ _ _ _ _ h
  have := record_intro (fields.map fieldName) written based env' vs (by simp [vlen]) (fun i f got y at' => by
    rw [List.getElem?_map, Option.map_eq_some_iff] at got
    obtain ⟨field, here, rfl⟩ := got
    obtain ⟨a, isA, fieldIs⟩ := fieldsAre i field here
    have looked := fieldAt_is _ _ _ _ _ _ at'
    unfold FieldIs at fieldIs
    cases e : written.find? (fun w => writtenName w == fieldName field) with
    | some w =>
      rw [e] at fieldIs looked
      obtain ⟨l, k, src, ex, _, looks⟩ := fieldIs
      dsimp only at looked
      rw [ex] at looked
      have := atomOf_local _ _ _ _ _ looked
      rw [atoms w (List.mem_of_find?_eq_some e) l k src ex, looks] at this
      rw [isA]; exact this
    | none =>
      rw [e] at fieldIs looked
      obtain ⟨b, bs, isB, looks, atB⟩ := fieldIs
      dsimp only at looked
      rw [baseIs b bs isB looks] at looked
      rw [isA, ← atB]; exact looked) 0 x record
  rw [is, this]; rfl

theorem record_stays (records : Records) (kind : «shapes».«Type») (spread : Option TE) (written : List Written)
    (layout : List Text) (stays : ∀ w ∈ written, «split».«inExpr» S T (thePlan records) (writtenValue w) false false
      = pure (writtenValue w))
    (s t : σ) (e : TE)
    (h : «split».«inExpr» S T (thePlan records) (recordAt 1 kind spread written layout) false false s
      = some (.ok e, t)) :
    ∃ spread', e = recordAt 1 kind spread' written layout ∧
      (match spread with
       | none => spread' = none
       | some one => ∃ other s' t', spread' = some other ∧
           «split».«inExpr» S T (thePlan records) one false false s' = some (.ok other, t')) := by
  unfold recordAt at h ⊢
  rw [«split».«inExpr».eq_def] at h
  dsimp only at h
  simp only [Bool.false_eq_true, if_false, pure_bind] at h
  obtain ⟨node, _, got, h⟩ := then_ok h
  cases h
  rw [«split».«inNode».eq_def] at got
  dsimp only at got
  have values : Trellis.map (m := E σ ε) written (fun one_ => do
      pure (← «split».«inField» S T (thePlan records) one_ (← if false = true then pure true else do pure false)))
        = pure (written.map id) := by
    refine map_on _ id written (fun w mem => ?_)
    have := stays w mem
    cases w with
    | «TFieldValue» name value =>
      simp only [Bool.false_eq_true, if_false, pure_bind, bind_pure]
      rw [«split».«inField».eq_def]
      dsimp only
      rw [show value = writtenValue (.«TFieldValue» name value) from rfl, this]
      simp [writtenValue]
  cases spread with
  | none =>
    simp only [pure_bind] at got
    simp only [Bool.false_eq_true, if_false, pure_bind, bind_pure, List.map_id] at got values
    rw [values, pure_bind] at got
    cases got
    exact ⟨none, rfl, rfl⟩
  | some one =>
    simp only [Bool.false_eq_true, if_false, pure_bind, bind_pure, bind_assoc, List.map_id] at got values
    obtain ⟨other, _, first, got⟩ := then_ok got
    rw [values, pure_bind] at got
    cases got
    exact ⟨some other, rfl, other, _, _, rfl, first⟩

theorem whole_step (records : Records) (env env' : Env) (stands : Stands records env env')
    (x : Text) (plainX : Plain x) (freshX : x ∉ env.map (·.«name»))
    (fields : List Field) (written : List Written) (base : Option Text) (p : Bool)
    (into' : records.get x = none)
    (labelsOnce : (fields.map fieldName).Nodup)
    (writtenOnce : (written.map writtenName).Nodup)
    (into : ∀ w ∈ written, writtenName w ∈ fields.map fieldName ∧ localValue w)
    (plainBase : ∀ b, base = some b → b ∈ env.map (·.«name») → Plain b)
    (same : ∀ b, base = some b → b ∈ env.map (·.«name») → ∀ fr, records.get b = some fr →
      fr.map fieldName = fields.map fieldName)
    (v : Value) (source : «claims».«eval» (valueExpr (.«Writes» x fields written base p)) env = some (.ok (some v)))
    (s t : σ) (e : TE)
    (h : «split».«inExpr» S T (thePlan records) (valueExpr (.«Writes» x fields written base p)) false false s
      = some (.ok e, t)) :
    Runs [.«TLet» 1 x e false false] env' (env' ++ [⟨v, x⟩])
      ∧ Stands records (env ++ [⟨v, x⟩]) (env' ++ [⟨v, x⟩]) := by
  obtain ⟨vs, isFields, vlen, fieldsAre, baseIs, writtenAtoms⟩ :=
    source_writes x fields written base p env v labelsOnce writtenOnce into source
  have written_is : ∀ w ∈ written, ∃ line kind src, writtenValue w = localAt line kind src ∧ records.get src = none
      ∧ look2 env' src = look2 env src := by
    intro w mem
    obtain ⟨l, k, src, a, ex, plainSrc, looks⟩ := writtenAtoms w mem
    obtain ⟨free, looks'⟩ := atom_unsplit records env env' stands src plainSrc a looks
    exact ⟨l, k, src, ex, free, looks'.trans looks.symm⟩
  unfold valueExpr at h
  obtain ⟨spread', isE, spreadIs⟩ := record_stays S T records _ _ written _ (fun w mem => by
    obtain ⟨l, k, src, ex, free, _⟩ := written_is w mem
    rw [ex]; exact local_stays S T records l k src free false false) s t e h
  have works : ∀ r, «claims».«eval» e env' = some (.ok r) → r = some v := by
    intro r h
    rw [isE] at h
    have looked := eval_record _ _ _ _ _ _ _ h
    have atoms : ∀ w ∈ written, ∀ line kind src, writtenValue w = localAt line kind src →
        look2 env' src = look2 env src := by
      intro w mem l k src ex
      obtain ⟨l', k', src', ex', _, looks⟩ := written_is w mem
      rw [ex] at ex'
      have : src = src' := by
        simp only [localAt] at ex'
        cases ex'; rfl
      rw [this]; exact looks
    rw [isFields]
    cases base with
    | none =>
      simp only [Option.map_none] at spreadIs
      subst spreadIs
      exact built_again fields written none env env' vs vlen fieldsAre atoms none
        (fun _ _ c => by cases c) r looked
    | some b =>
      simp only [Option.map_some] at spreadIs
      obtain ⟨other, s', t', isSome, made⟩ := spreadIs
      subst isSome
      obtain ⟨found, got, rest⟩ := looked
      obtain ⟨bs, looks⟩ := baseIs b rfl
      have inEnv := look2_mem _ _ _ looks
      have plainB := plainBase b rfl inEnv
      have found_is : found = some (.«Fields» bs) := by
        cases isSplit : records.get b with
        | none =>
          rw [local_stays S T records 1 atomKind b isSplit false false] at made
          cases made
          rw [eval_local _ _ _ _ _ got]
          exact ((stands b plainB).1 isSplit).trans looks
        | some fr =>
          obtain ⟨node, rebuilt, is⟩ := local_rebuilt S T records _ _ b fr isSplit false false _ _ _ made
          subst is
          obtain ⟨vs', isF, held, _, once⟩ := (stands b plainB).2 fr isSplit _ looks
          cases isF
          exact rebuilt_eval env' b fr bs 1 atomKind node once held rebuilt found got
      subst found_is
      dsimp only at rest
      exact built_again fields written (some b) env env' vs vlen fieldsAre atoms (some bs)
        (fun b' bs' c l => by cases c; rw [looks] at l; cases l; rfl) r rest
  refine ⟨.cons works (.nil _), ?_⟩
  exact inv_extend records env env' [⟨v, x⟩] x v stands plainX
    (fun c m => by
      rw [List.mem_singleton] at m; subst m
      exact .inr (.inr ⟨rfl, into'⟩))
    (fun fr c => by rw [into'] at c; cases c)
    (fun _ => by rw [look2_snoc, if_pos rfl])

/-! A step that reads a field, and the value returned. -/

theorem read_step (records : Records) (env env' : Env) (stands : Stands records env env')
    (plains : ∀ n ∈ env.map (·.«name»), Plain n) (x record : Text) (offset : Int) (plainX : Plain x)
    (into' : records.get x = none) (v : Value)
    (source : «claims».«eval» (valueExpr (.«Reads» x record offset)) env = some (.ok (some v)))
    (s t : σ) (e : TE)
    (h : «split».«inExpr» S T (thePlan records) (valueExpr (.«Reads» x record offset)) false false s
      = some (.ok e, t)) :
    Runs [.«TLet» 1 x e false false] env' (env' ++ [⟨v, x⟩])
      ∧ Stands records (env ++ [⟨v, x⟩]) (env' ++ [⟨v, x⟩]) := by
  unfold valueExpr at source h
  have looked := eval_field _ _ _ _ _ _ _ _ source
  obtain ⟨bs, looks, low, a, isA, isV⟩ : ∃ bs, look2 env record = some (.«Fields» bs) ∧ 0 ≤ offset
      ∧ ∃ a, bs[offset.toNat]? = some a ∧ v = .«Atom» a := by
    unfold fieldOfValue at looked
    cases e : look2 env record with
    | none => rw [e] at looked; cases looked
    | some one =>
      rw [e] at looked
      cases one with
      | «Atom» _ => cases looked
      | «Fields» bs =>
        dsimp only at looked
        by_cases low : 0 ≤ offset
        · rw [if_pos low] at looked
          obtain ⟨a, isA, is⟩ := Option.map_eq_some_iff.mp looked.symm
          exact ⟨bs, rfl, low, a, isA, is.symm⟩
        · rw [if_neg low] at looked; cases looked
  have plainR := plains record (look2_mem _ _ _ looks)
  have works : ∀ r, «claims».«eval» e env' = some (.ok r) → r = some v := by
    intro r works
    rw [«split».«inExpr».eq_def] at h
    dsimp only at h
    simp only [Bool.false_eq_true, if_false, pure_bind] at h
    obtain ⟨node, _, got, h⟩ := then_ok h
    cases h
    rw [«split».«inNode».eq_def] at got
    have recs : (thePlan records).records = records := rfl
    unfold localAt at got
    dsimp only at got
    simp only [meant_is, pure_bind, recs] at got
    cases isSplit : records.get record with
    | none =>
      rw [isSplit] at got
      dsimp only at got
      have stays := local_stays S T records 1 atomKind record isSplit false false
      unfold localAt at stays
      simp only [Bool.false_eq_true, if_false, pure_bind, bind_pure, stays] at got
      cases got
      have := eval_field 1 atomKind 1 atomKind record offset env' r works
      rw [this, (stands record plainR).1 isSplit, ← looked]
    | some fr =>
      rw [isSplit] at got
      dsimp only at got
      obtain ⟨vs, isF, held, _, _⟩ := (stands record plainR).2 fr isSplit _ looks
      cases isF
      have small : offset.toNat < bs.length := (List.getElem?_eq_some_iff.mp isA).1
      have inFr : offset.toNat < fr.length := by have := held.1; omega
      have index : Trellis.index fr offset = some (.ok fr[offset.toNat]) := by
        have e : offset = (offset.toNat : Int) := by omega
        conv => lhs; rw [e]
        exact index_of _ _ _ (List.getElem?_eq_getElem inFr)
      obtain ⟨field, _, hf, got⟩ := then_ok got
      have := lifted_ok hf
      rw [index] at this
      cases this
      obtain ⟨name, _, hn, got⟩ := then_ok got
      have := lifted_ok hn
      have named : «split».«nameOfField» fr[offset.toNat] = pure (fieldName fr[offset.toNat]) := by
        cases fr[offset.toNat]; simp [«split».«nameOfField», fieldName]
      rw [named] at this
      cases this
      cases got
      obtain ⟨a', isA', lookA⟩ := held.2 offset.toNat fr[offset.toNat] (List.getElem?_eq_getElem inFr)
      rw [isA] at isA'
      cases isA'
      have := eval_local 1 atomKind (dotted record (fieldName fr[offset.toNat])) env' r works
      rw [this, lookA, isV]
  refine ⟨.cons works (.nil _), ?_⟩
  exact inv_extend records env env' [⟨v, x⟩] x v stands plainX
    (fun c m => by
      rw [List.mem_singleton] at m; subst m
      exact .inr (.inr ⟨rfl, into'⟩))
    (fun fr c => by rw [into'] at c; cases c)
    (fun _ => by rw [look2_snoc, if_pos rfl])

theorem return_step (records : Records) (env env' : Env) (stands : Stands records env env')
    (plains : ∀ n ∈ env.map (·.«name»), Plain n) (result : Text) (s t : σ) (e : TE)
    (h : «split».«inExpr» S T (thePlan records) (localAt 1 atomKind result) true true s = some (.ok e, t))
    (wanted : Value) (looks : look2 env result = some wanted) (r : Option Value)
    (works : «claims».«eval» e env' = some (.ok r)) : r = some wanted := by
  have plainR := plains result (look2_mem _ _ _ looks)
  cases isSplit : records.get result with
  | none =>
    rw [local_stays S T records 1 atomKind result isSplit true true] at h
    cases h
    rw [eval_local _ _ _ _ _ works, (stands result plainR).1 isSplit, looks]
  | some fr =>
    obtain ⟨node, rebuilt, is⟩ := local_rebuilt S T records _ _ result fr isSplit true true _ _ _ h
    subst is
    obtain ⟨vs, isF, held, _, once⟩ := (stands result plainR).2 fr isSplit _ looks
    subst isF
    exact rebuilt_eval env' result fr vs 1 atomKind node once held rebuilt r works

/-! The whole body, step by step. -/

inductive Follows : List Step → Env → Env → Prop where
  | nil (env : Env) : Follows [] env env
  | cons {s : Step} {rest : List Step} {env after : Env} {v : Value}
      (works : «claims».«eval» (valueExpr s) env = some (.ok (some v)))
      (more : Follows rest (env ++ [⟨v, stepName s⟩]) after) : Follows (s :: rest) env after

theorem follow_ok (steps : List Step) (at' : Int) (env after : Env) (low : 0 ≤ at')
    (h : «claims».«follow» steps at' env = some (.ok (some after))) : Follows (steps.drop at'.toNat) env after := by
  induction size : steps.length - at'.toNat generalizing at' env with
  | zero =>
    have high : at' ≥ Trellis.length steps := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«follow».eq_def] at h
    simp [low', high, pure_ok] at h
    rw [List.drop_eq_nil_of_le (by omega), h]
    exact .nil _
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length steps := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    have small : at'.toNat < steps.length := by omega
    have n1 : (at' + 1).toNat = at'.toNat + 1 := by omega
    have got : Trellis.index steps at' = some (.ok steps[at'.toNat]) := by
      have e : at' = (at'.toNat : Int) := by omega
      conv => lhs; rw [e]
      exact index_of _ _ _ (List.getElem?_eq_getElem small)
    rw [«claims».«follow».eq_def] at h
    simp only [low', high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure, got,
      ok_bind, asLet_is, letOf] at h
    obtain ⟨found, ran, h⟩ := (bind_ok _ _ _).mp h
    cases found with
    | none => simp [pure_ok] at h
    | some v =>
      simp only [bind_pure, pure_bind] at h
      obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
      have next_is : next = at' + 1 := add_ok _ _ _ add
      subst next_is
      have later := ih (at' + 1) _ (by omega) h (by omega)
      rw [n1] at later
      rw [List.drop_eq_getElem_cons small]
      exact .cons ran later

theorem all_steps (records : Records)
    (statements : List TS) (result : Text) (after : Env) :
    ∀ (rest : List Step) (k : Nat) (env env' : Env) (shapes : List Shape) (done out : List TS) (s t : σ),
      statements.drop k = rest.map letOf ++ [.«TReturn» 1 (some (localAt 1 atomKind result))] →
      Stands records env env' → Fit (env.map (·.«name»)) shapes rest →
      (∀ n ∈ env.map (·.«name»), Plain n) →
      (∀ r fr, records.get r = some fr → r ∈ env.map (·.«name») → (⟨fr, r⟩ : Shape) ∈ shapes) →
      (∀ one ∈ rest, Good records one) → Follows rest env after →
      «split».«rewrittenAll» S T (thePlan records) statements (k : Int) done s = some (.ok out, t) →
      ∃ lets ret env'', out = done ++ lets ++ [.«TReturn» 1 (some ret)] ∧ Runs lets env' env''
        ∧ ∀ wanted, look2 after result = some wanted → ∀ r,
            «claims».«eval» ret env'' = some (.ok r) → r = some wanted := by
  intro rest
  have recs : (thePlan records).records = records := rfl
  induction rest with
  | nil =>
    intro k env env' shapes done out s t at' stands _ plains _ _ follows h
    cases follows
    simp only [List.map_nil, List.nil_append] at at'
    have here : statements[k]? = some (.«TReturn» 1 (some (localAt 1 atomKind result))) := by
      have := congrArg (fun l => l[0]?) at'
      simpa using this
    have size : statements.length = k + 1 := by
      have := congrArg List.length at'
      simp at this; omega
    have high : ¬ (k : Int) ≥ Trellis.length statements := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«rewrittenAll».eq_def] at h
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind] at h
    obtain ⟨one, _, hone, h⟩ := then_ok h
    have := lifted_ok hone
    rw [index_of _ _ _ here] at this
    cases this
    dsimp only at h
    obtain ⟨next', _, hn, h⟩ := then_ok h
    obtain ⟨value, _, hv, hn⟩ := then_ok hn
    cases hn
    unfold «split».«returned» at hv
    dsimp only at hv
    obtain ⟨e, _, he, hv⟩ := then_ok hv
    cases hv
    obtain ⟨sum, _, hs, h⟩ := then_ok h
    have sum_is : sum = ((k + 1 : Nat) : Int) := by have := add_ok _ _ _ (lifted_ok hs); omega
    subst sum_is
    have over : ((k + 1 : Nat) : Int) ≥ Trellis.length statements := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«rewrittenAll».eq_def] at h
    simp only [over, decide_true, if_true, pure_bind] at h
    cases h
    exact ⟨[], e, env', by simp, .nil _, fun wanted looks r works =>
      return_step S T records _ _ stands plains result _ _ _ he wanted looks r works⟩
  | cons step rest ih =>
    intro k env env' shapes done out s t at' stands fit plains shaped goods follows h
    cases follows with
    | @cons _ _ _ _ v source follows =>
    have here : statements[k]? = some (letOf step) := by
      have := congrArg (fun l => l[0]?) at'
      simpa using this
    have later : statements.drop (k + 1) = rest.map letOf ++ [.«TReturn» 1 (some (localAt 1 atomKind result))] := by
      rw [← List.drop_drop, at']; rfl
    have small : k < statements.length := (List.getElem?_eq_some_iff.mp here).1
    have high : ¬ (k : Int) ≥ Trellis.length statements := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«split».«rewrittenAll».eq_def] at h
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind] at h
    obtain ⟨one, _, hone, h⟩ := then_ok h
    have := lifted_ok hone
    rw [index_of _ _ _ here] at this
    cases this
    unfold letOf at h
    dsimp only at h
    obtain ⟨more, u, step_made, h⟩ := then_ok h
    obtain ⟨sum, _, hs, h⟩ := then_ok h
    have sum_is : sum = ((k + 1 : Nat) : Int) := by have := add_ok _ _ _ (lifted_ok hs); omega
    subst sum_is
    have good := goods step List.mem_cons_self
    have goodRest := fun one m => goods one (List.mem_cons_of_mem _ m)
    have names : (env ++ [(⟨v, stepName step⟩ : Binding)]).map (·.«name»)
        = env.map (·.«name») ++ [stepName step] := by simp
    have finish : ∀ (lets : List TS) (extra : Env) (shapes' : List Shape), more = done ++ lets →
        Runs lets env' (env' ++ extra) → Stands records (env ++ [⟨v, stepName step⟩]) (env' ++ extra) →
        Fit (env.map (·.«name») ++ [stepName step]) shapes' rest → Plain (stepName step) →
        (∀ r fr, records.get r = some fr → r ∈ env.map (·.«name») ++ [stepName step] →
          (⟨fr, r⟩ : Shape) ∈ shapes') →
        ∃ lets ret env'', out = done ++ lets ++ [.«TReturn» 1 (some ret)] ∧ Runs lets env' env''
          ∧ ∀ wanted, look2 after result = some wanted → ∀ r,
              «claims».«eval» ret env'' = some (.ok r) → r = some wanted := by
      intro lets extra shapes' made runs stands' fit' plainX shaped'
      obtain ⟨lets', ret, env'', is, runs', works⟩ := ih (k + 1) _ (env' ++ extra) shapes' more out _ _ later stands'
        (names ▸ fit') (names ▸ fun n m => by
          rcases List.mem_append.mp m with m | m
          · exact plains n m
          · rw [List.mem_singleton] at m; exact m ▸ plainX)
        (names ▸ shaped') goodRest follows h
      refine ⟨lets ++ lets', ret, env'', ?_, runs.append runs', works⟩
      rw [is, made]; simp
    cases fit with
    | @writes _ _ name fields written base p _ plainName fresh labels labelsOnce writtenOnce into same fit =>
      simp only [stepName] at step_made finish names
      have shaped' : ∀ r fr, records.get r = some fr → r ∈ env.map (·.«name») ++ [name] →
          (⟨fr, r⟩ : Shape) ∈ shapes ++ [⟨fields, name⟩] := by
        intro r fr is m
        rcases List.mem_append.mp m with m | m
        · exact List.mem_append_left _ (shaped r fr is m)
        · rw [List.mem_singleton] at m
          subst m
          unfold Good at good
          dsimp only at good
          rw [is] at good
          cases p
          · cases good
          · simp only [if_true, Option.some.injEq] at good
            subst good
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      have plainBase : ∀ b, base = some b → b ∈ env.map (·.«name») → Plain b := fun b _ m => plains b m
      have same' : ∀ b, base = some b → b ∈ env.map (·.«name») → ∀ fr, records.get b = some fr →
          fr.map fieldName = fields.map fieldName := fun b isB m fr isFr =>
        (same _ (shaped b fr isFr m) isB).symm
      cases isSplit : records.get name with
      | some fr =>
        rw [recs, isSplit] at step_made
        dsimp only at step_made
        have fr_is : fr = fields := by
          unfold Good at good
          dsimp only at good
          rw [isSplit] at good
          cases p
          · cases good
          · simpa using good
        subst fr_is
        obtain ⟨lets, extra, made, runs, stands'⟩ := split_step S T records env env' stands name
          plainName fresh fr written base p isSplit labels labelsOnce writtenOnce into plainBase same' v source
          done more _ _ step_made
        exact finish lets extra _ made runs stands' fit plainName shaped'
      | none =>
        rw [recs, isSplit] at step_made
        dsimp only at step_made
        obtain ⟨e, _, he, step_made⟩ := then_ok step_made
        cases step_made
        obtain ⟨runs, stands'⟩ := whole_step S T records env env' stands name plainName fresh fields written base p
          isSplit labelsOnce writtenOnce into plainBase same' v source _ _ _ he
        exact finish _ [⟨v, name⟩] _ rfl runs stands' fit plainName shaped'
    | @reads _ _ name record offset _ plainName fresh fit =>
      simp only [stepName] at step_made finish names
      have free : records.get name = none := good
      rw [recs, free] at step_made
      dsimp only at step_made
      obtain ⟨e, _, he, step_made⟩ := then_ok step_made
      cases step_made
      obtain ⟨runs, stands'⟩ := read_step S T records env env' stands plains name record offset plainName free v
        source _ _ _ he
      refine finish _ [⟨v, name⟩] shapes rfl runs stands' fit plainName (fun r fr is m => ?_)
      rcases List.mem_append.mp m with m | m
      · exact shaped r fr is m
      · rw [List.mem_singleton] at m
        rw [m, free] at is
        cases is

theorem Proof.«claims».«rewritingKeepsResult».holds : Claim.«claims».«rewritingKeepsResult».holds := by
  intro steps result number env claim
  unfold «claims».«rewritingKeepsResult» at claim
  simp only [bind_ok] at claim
  obtain ⟨clean, hclean, claim⟩ := claim
  cases clean with
  | false => simp [pure_ok] at claim
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_ok] at claim
  obtain ⟨names, hnames, fits, hfits, claim⟩ := claim
  rw [map_is _ (fun b : Binding => b.«name») (fun _ => rfl), pure_ok] at hnames
  cases hnames
  cases fits with
  | false => simp [pure_ok] at claim
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_ok] at claim
  obtain ⟨followed, hfollow, claim⟩ := claim
  cases followed with
  | none => simp [pure_ok] at claim
  | some after =>
  simp only [bind_ok] at claim
  obtain ⟨last, hlast, found, hfound, claim⟩ := claim
  cases found with
  | none => simp [pure_ok] at claim
  | some wanted =>
  simp only [pure_bind, bind_ok] at claim
  obtain ⟨records, hchosen, lets, hlets, returned, hreturned, claim⟩ := claim
  rw [map_is _ letOf asLet_is, pure_ok] at hlets
  cases hlets
  rw [local_is, pure_ok] at hreturned
  cases hreturned
  have records_is := chosen_ok _ 0 _ _ (by omega) hchosen
  simp only [Int.toNat_zero, List.drop_zero] at records_is
  have plan_is : (⟨Map.empty, text "", [], records, text ""⟩ : Plan) = thePlan records := rfl
  rw [plan_is] at claim
  obtain ⟨_, run_body⟩ := run_counted _ _ _ _ claim
  obtain ⟨made, u, hbody, hgave⟩ := then_ok run_body
  have plains : ∀ n ∈ env.map (·.«name»), Plain n := by
    intro n m
    obtain ⟨b, inEnv, rfl⟩ := List.mem_map.mp m
    exact isPlain_ok _ (all_ok _ _ hclean b inEnv)
  have fit := fit_ok _ 0 _ _ (by omega) hfits
  simp only [Int.toNat_zero, List.drop_zero] at fit
  have follows := follow_ok _ 0 _ _ (by omega) hfollow
  simp only [Int.toNat_zero, List.drop_zero] at follows
  have looks : look2 after result = some wanted :=
    (found_is after result _ ((bind_ok _ _ _).mpr ⟨last, hlast, hfound⟩)).symm
  obtain ⟨once, fresh⟩ := fit_fresh fit
  have absent : ∀ n ∈ env.map (·.«name»), records.get n = none := by
    intro n m
    rw [records_is, fold_other _ _ _ (fun c => (fresh n c).1 m), Map.get_empty]
  have goods : ∀ one ∈ steps, Good records one := by
    rw [records_is]
    exact fold_good steps _ once (fun n _ => Map.get_empty n)
  have stands : Stands records env env := fun n _ => ⟨fun _ => rfl, fun fr isFr v looked => by
    rw [absent n (look2_mem _ _ _ looked)] at isFr; cases isFr⟩
  unfold «split».«inBody» at hbody
  dsimp only at hbody
  obtain ⟨block, _, hb, hbody⟩ := then_ok hbody
  cases hbody
  unfold «split».«rewrittenBlock» at hb
  try dsimp only at hb
  obtain ⟨statements, _, hs, hb⟩ := then_ok hb
  cases hb
  obtain ⟨lets, ret, env'', is, runs, works⟩ := all_steps _ _ records
    _ result after steps 0 env env [] [] statements _ _ (by simp) stands fit plains
    (fun r fr isFr m => by rw [absent r m] at isFr; cases isFr) goods follows hs
  dsimp only at hgave
  have gave := lifted_ok hgave
  rw [is, List.nil_append] at gave
  have := gave_runs lets env env'' runs wanted 1 ret wanted (works wanted looks) [] false (by simpa using gave)
  exact absurd (sameHeld_self wanted false this) (by simp)
