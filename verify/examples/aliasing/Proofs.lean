import Model
/-!
`let`s that only give a record held as its fields another name are left out,
and reading such a name reads the fields of that record.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Trellis

abbrev TE := «typed».«TExpr»
abbrev Written := «typed».«TFieldValue»
abbrev Field := «shapes».«Field»
abbrev Named := «record name value» Text Text
abbrev Let := «record name of» Text Text
abbrev Seen := «record env plain record» (List Named) (List Named) (List Text)
abbrev Parts := «record bindings values» (List Written) (List TE)
abbrev Records := Map Text (List Field)
abbrev Plan := «record aliases id params records worker» (Map Text Text) Text (List Text) Records Text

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

theorem map_is {α β : Type} (f : α → M β) (g : α → β) (same : ∀ a, f a = pure (g a)) (list : List α) :
    Trellis.map (m := M) list f = pure (list.map g) := by
  have : f = fun a => pure (g a) := funext same
  subst this
  exact List.mapM_pure

theorem lookUp_at (env : List Named) (name : Text) (at' : Int) (r : Option Text)
    (last : Trellis.sub (Trellis.length env) 1 = some (.ok at'))
    (h : «claims».«lookUp» env name at' = some (.ok r)) : r = look env name := lookUp_all _ _ _ _ last h

def fieldSource (name : Text) (line : Int) : Field → Text × Int × «shapes».«Type»
  | .«Field» field kind => ((name ++ text ".") ++ field, line, kind)

theorem fieldValues_ok (name : Text) (line : Int) (fields : List Field) (env : List Named) (at' : Int)
    (done out : List Text) (low : 0 ≤ at')
    (h : «claims».«fieldValues» name fields env at' done = some (.ok (some out))) :
    out = done ++ (fields.drop at'.toNat).map (fun f => (look env (fieldSource name line f).1).getD [])
      ∧ ∀ f ∈ fields.drop at'.toNat, ∃ v, look env (fieldSource name line f).1 = some v := by
  induction size : fields.length - at'.toNat generalizing at' done with
  | zero =>
    have high : at' ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«fieldValues»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    cases h
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length fields := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«fieldValues»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    have got := (index_ok _ _ _ hhere).2
    rw [drop_of_get _ _ _ got]
    obtain ⟨field, kind⟩ := here
    dsimp only at h
    obtain ⟨last, hlast, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨found, hfound, h⟩ := (bind_ok _ _ _).mp h
    have is := lookUp_at _ _ _ _ hlast hfound
    cases found with
    | none => simp [pure_ok] at h
    | some v =>
      dsimp only at h
      obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
      cases add_ok _ _ _ hsum
      have next : (at' + 1).toNat = at'.toNat + 1 := by omega
      obtain ⟨one, two⟩ := ih (at' + 1) _ (by omega) h (by omega)
      rw [next] at one two
      refine ⟨?_, fun f mem => ?_⟩
      · rw [one]
        have here' : look env (name ++ (text "." ++ field)) = some v := by
          rw [← List.append_assoc]; exact is.symm
        simp [fieldSource, here']
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨v, is.symm⟩
        · exact two f mem

def nameExpr (line : Int) (kind : «shapes».«Type») (name : Text) : TE :=
  «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» name)

theorem look_past (env extra : List Named) (x : Text) (other : ∀ b ∈ extra, b.«name» ≠ x) :
    look (env ++ extra) x = look env x := by
  unfold look
  rw [List.reverse_append, List.find?_append]
  have : extra.reverse.find? (fun b => b.«name» == x) = none := by
    rw [List.find?_eq_none]
    intro b mem
    simpa using other b (List.mem_reverse.mp mem)
  rw [this, Option.none_or]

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

def bare (aliases : Map Text Text) (records : Records) : Plan := ⟨aliases, text "", [], records, text ""⟩

/-- What the plan knows: every other name of the record stands for `root`. -/
def Knows (root : Text) (names : List Text) (aliases : Map Text Text) : Prop :=
  ∀ x, aliases.get x = if x ∈ names ∧ x ≠ root then some root else none

theorem meant_knows (root : Text) (names : List Text) (aliases : Map Text Text) (records : Records)
    (knows : Knows root names aliases) (x : Text) :
    «split».«meant» (bare aliases records) x = pure (if x ∈ names then root else x) := by
  have the : (bare aliases records).aliases = aliases := rfl
  unfold «split».«meant»
  simp only [the, knows x]
  by_cases mem : x ∈ names
  · by_cases same : x = root
    · subst same; simp [mem]
    · simp [mem, same]
  · simp [mem]

theorem inExpr_local {σ ε : Type} (S : «split».«Splitting».Ops σ ε) (T : «types».«Types».Ops σ ε)
    (aliases : Map Text Text) (records : Records) (line : Int) (kind : «shapes».«Type») (name : Text)
    (same : «split».«meant» (bare aliases records) name = pure name) (free : records.get name = none) :
    «split».«inExpr» S T (bare aliases records) (nameExpr line kind name) false false
      = pure (nameExpr line kind name) := by
  unfold nameExpr
  have the : (bare aliases records).records = records := rfl
  have lifted : (liftM (pure name : M Text) : E σ ε Text) = pure name := by funext s; rfl
  rw [«split».«inExpr»]
  dsimp only
  simp only [Bool.false_eq_true, ite_false, pure_bind, bind_pure]
  rw [«split».«inNode».eq_def]
  dsimp only
  simp [same, the, free, lifted]

theorem among_ok (list : List Text) (name : Text) (at' : Int) (b : Bool) (low : 0 ≤ at')
    (h : «claims».«among» list name at' = some (.ok b)) : b = decide (name ∈ list.drop at'.toNat) := by
  induction size : list.length - at'.toNat generalizing at' with
  | zero =>
    have high : at' ≥ Trellis.length list := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«among»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length list := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«among»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    have got := (index_ok _ _ _ hhere).2
    rw [drop_of_get _ _ _ got]
    by_cases same : here = name
    · have : (here == name) = true := by simpa using same
      simp only [this, ite_true, pure_ok] at h
      subst h; simp [same]
    · have : (here == name) = false := by simpa using same
      simp only [this, Bool.false_eq_true, ite_false] at h
      obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
      cases add_ok _ _ _ hsum
      have next : (at' + 1).toNat = at'.toNat + 1 := by omega
      have := ih (at' + 1) (by omega) h (by omega)
      rw [this, next]
      have other : name ≠ here := fun e => same e.symm
      simp [other]

/-- A `let` that stays: its name, the name it reads and what that held. -/
structure Kept where
  name : Text
  source : Text
  value : Text

def named (q : Kept) : Named := ⟨q.name, q.value⟩

/-- Each reads what it says, after those before it. -/
def Reads (env : List Named) (kept : List Kept) : Prop :=
  ∀ (k : Nat) (q : Kept), kept[k]? = some q → look (env ++ (kept.take k).map named) q.source = some q.value

theorem reads_snoc (env : List Named) (kept : List Kept) (q : Kept) (before : Reads env kept)
    (new : look (env ++ kept.map named) q.source = some q.value) : Reads env (kept ++ [q]) := by
  intro k p got
  by_cases small : k < kept.length
  · rw [List.getElem?_append_left small] at got
    rw [List.take_append_of_le_length (by omega)]
    exact before k p got
  · rw [List.getElem?_append_right (by omega)] at got
    have zero : k - kept.length = 0 := by
      cases e : k - kept.length with
      | zero => rfl
      | succ n => rw [e] at got; cases got
    rw [zero] at got
    have is : p = q := (Option.some.inj got).symm
    have len : k = kept.length := by omega
    rw [is, len, List.take_left]
    exact new

def stays (line : Int) (kind : «shapes».«Type») (q : Kept) : Written := .«TFieldValue» q.name (nameExpr line kind q.source)

def theLet (line : Int) (kind : «shapes».«Type») (l : Let) : Written := .«TFieldValue» l.«name» (nameExpr line kind l.«of»)

theorem look_none (a b : List Named) (x : Text) (h : look (a ++ b) x = none) : look a x = none := by
  unfold look at h ⊢
  rw [List.reverse_append, List.find?_append] at h
  cases e : b.reverse.find? (fun n => n.«name» == x) with
  | none => rw [e] at h; simpa using h
  | some v => rw [e] at h; simp at h

/-- What following the `let`s and leaving them out have come to agree on. -/
structure Agree (root : Text) (fields : List Field) (env : List Named) (line : Int) (kind : «shapes».«Type»)
    (seen : Seen) (aliases : Map Text Text) (done : List Written) (kept : List Kept) : Prop where
  knows : Knows root seen.«record» aliases
  root_in : root ∈ seen.«record»
  plain_is : seen.«plain» = kept.map named
  env_is : seen.«env» = env ++ kept.map named
  reads : Reads env kept
  new : ∀ q ∈ kept, look env q.name = none
  done_is : done = kept.map (stays line kind)

theorem walk_ok {σ ε : Type} (S : «split».«Splitting».Ops σ ε) (T : «types».«Types».Ops σ ε)
    (root : Text) (fields : List Field) (env : List Named) (line : Int) (kind : «shapes».«Type»)
    (lets : List Let) (at' : Int) (low : 0 ≤ at') (seen final : Seen) (aliases : Map Text Text)
    (done : List Written) (kept : List Kept)
    (out : «record bindings plan» (List Written) Plan) (s t : σ)
    (agree : Agree root fields env line kind seen aliases done kept)
    (hfollow : «claims».«follow» root lets at' seen = some (.ok (some final)))
    (hbound : «split».«boundFirst» S T (bare aliases (Map.empty.set root fields)) (lets.map (theLet line kind)) at' done s
      = some (.ok out, t)) :
    ∃ aliases' kept', out.«plan» = bare aliases' (Map.empty.set root fields) ∧
      Agree root fields env line kind final aliases' out.«bindings» kept' := by
  induction size : lets.length - at'.toNat generalizing at' seen aliases done kept s t with
  | zero =>
    have high : at' ≥ Trellis.length lets := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have high' : at' ≥ Trellis.length (lets.map (theLet line kind)) := by
      unfold Trellis.length; simp only [List.length_map, Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«follow»] at hfollow
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at hfollow
    cases hfollow
    rw [«split».«boundFirst»] at hbound
    simp only [high', decide_true, ite_true, pure_bind, bind_pure] at hbound
    cases hbound
    exact ⟨aliases, kept, rfl, agree⟩
  | succ k ih =>
    have small : at'.toNat < lets.length := by omega
    have high : ¬ at' ≥ Trellis.length lets := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have high' : ¬ at' ≥ Trellis.length (lets.map (theLet line kind)) := by
      unfold Trellis.length; simp only [List.length_map, Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    have next : (at' + 1).toNat = at'.toNat + 1 := by omega
    rw [«claims».«follow»] at hfollow
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at hfollow
    obtain ⟨one, hone, hfollow⟩ := (bind_ok _ _ _).mp hfollow
    have got := (index_ok _ _ _ hone).2
    rw [List.getElem?_eq_getElem small] at got
    have is : one = lets[at'.toNat] := (Option.some.inj got).symm
    rw [«split».«boundFirst»] at hbound
    simp only [high', decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at hbound
    obtain ⟨written, u1, hw, hbound⟩ := then_ok hbound
    have written_is : written = theLet line kind one := by
      have g := (index_ok _ _ _ (lifted_ok hw)).2
      rw [List.getElem?_map, List.getElem?_eq_getElem small] at g
      rw [is]; exact (Option.some.inj g).symm
    subst written_is
    obtain ⟨name, of⟩ := one
    unfold theLet at hbound
    dsimp only at hbound hfollow
    -- the name is new
    obtain ⟨isTaken, htaken, hfollow⟩ := (bind_ok _ _ _).mp hfollow
    cases isTaken with
    | true => simp [pure_ok] at hfollow
    | false =>
    simp only [Bool.false_eq_true, ite_false, pure_bind] at hfollow
    obtain ⟨hash, hhash, hfollow⟩ := (bind_ok _ _ _).mp hfollow
    cases hash with
    | true => simp [pure_ok] at hfollow
    | false =>
    simp only [Bool.false_eq_true, ite_false, pure_bind] at hfollow
    unfold «claims».«taken» at htaken
    have notRoot : name ≠ root := by
      intro same
      have : (name == root) = true := by simpa using same
      simp [this, pure_ok] at htaken
    have differs : (name == root) = false := by simpa using notRoot
    simp only [differs, Bool.false_eq_true, ite_false, bind_pure] at htaken
    obtain ⟨there, hthere, htaken⟩ := (bind_ok _ _ _).mp htaken
    cases there with
    | true => simp [pure_ok] at htaken
    | false =>
    replace htaken : «claims».«held» seen.«env» name = some (.ok false) := by
      exact htaken
    have notOther : name ∉ seen.«record» := by
      have := among_ok _ _ 0 _ (by omega) hthere
      simp only [Int.toNat_zero, List.drop_zero] at this
      simpa using this.symm
    have free : look seen.«env» name = none := by
      unfold «claims».«held» at htaken
      obtain ⟨last, hlast, htaken⟩ := (bind_ok _ _ _).mp htaken
      obtain ⟨found, hfound, htaken⟩ := (bind_ok _ _ _).mp htaken
      have := lookUp_at _ _ _ _ hlast hfound
      cases found with
      | none => exact this.symm
      | some v => simp [pure_ok] at htaken
    -- whether it names the record
    obtain ⟨isAlias, halias, hfollow⟩ := (bind_ok _ _ _).mp hfollow
    have alias_is := among_ok _ _ 0 _ (by omega) halias
    simp only [Int.toNat_zero, List.drop_zero] at alias_is
    have meant := meant_knows root seen.«record» aliases (Map.empty.set root fields) agree.knows
    have records : (bare aliases (Map.empty.set root fields)).records = Map.empty.set root fields := rfl
    have aliases_field : (bare aliases (Map.empty.set root fields)).aliases = aliases := rfl
    obtain ⟨aliased, u2, ha, hbound⟩ := then_ok hbound
    have aliased_is : aliased = if of ∈ seen.«record» then some root else none := by
      have h := lifted_ok ha
      unfold «split».«aliased» nameExpr at h
      simp only [bind_pure, pure_bind, meant, records] at h
      by_cases mem : of ∈ seen.«record»
      · simp only [mem, ite_true, Map.get_set_self, pure_bind, pure_ok] at h
        simp only [mem, ite_true]; exact h.symm
      · have other : of ≠ root := fun e => mem (e ▸ agree.root_in)
        simp only [mem, ite_false, Map.get_set_other _ _ _ _ other, Map.get_empty, pure_ok] at h
        simp only [mem, ite_false]; exact h.symm
    by_cases mem : of ∈ seen.«record»
    · have yes : isAlias = true := by rw [alias_is]; simpa using mem
      subst yes
      simp only [ite_true] at hfollow
      obtain ⟨sum, hsum, hfollow⟩ := (bind_ok _ _ _).mp hfollow
      cases add_ok _ _ _ hsum
      simp only [aliased_is, mem, ite_true] at hbound
      obtain ⟨sum', u3, hsum', hbound⟩ := then_ok hbound
      cases add_ok _ _ _ (lifted_ok hsum')
      refine ih (at' + 1) (by omega) _ (aliases.set name root) done kept _ _ ?_ hfollow hbound (by omega)
      · exact {
          knows := by
            intro x
            show (aliases.set name root).get x = if x ∈ seen.«record» ++ [name] ∧ x ≠ root then some root else none
            by_cases same : x = name
            · subst same
              rw [Map.get_set_self]
              simp [notRoot]
            · rw [Map.get_set_other _ _ _ _ same, agree.knows x]
              simp [same]
          root_in := List.mem_append_left _ agree.root_in
          plain_is := agree.plain_is
          env_is := agree.env_is
          reads := agree.reads
          new := agree.new
          done_is := agree.done_is }
    · have no : isAlias = false := by rw [alias_is]; simpa using mem
      subst no
      simp only [Bool.false_eq_true, ite_false] at hfollow
      obtain ⟨last, hlast, hfollow⟩ := (bind_ok _ _ _).mp hfollow
      obtain ⟨found, hfound, hfollow⟩ := (bind_ok _ _ _).mp hfollow
      have value := lookUp_at _ _ _ _ hlast hfound
      cases found with
      | none => simp [pure_ok] at hfollow
      | some v =>
      dsimp only at hfollow
      obtain ⟨sum, hsum, hfollow⟩ := (bind_ok _ _ _).mp hfollow
      cases add_ok _ _ _ hsum
      simp only [aliased_is, mem, ite_false] at hbound
      obtain ⟨sum', u3, hsum', hbound⟩ := then_ok hbound
      cases add_ok _ _ _ (lifted_ok hsum')
      obtain ⟨value', u4, hin, hbound⟩ := then_ok hbound
      have other : of ≠ root := fun e => mem (e ▸ agree.root_in)
      have value_is : value' = nameExpr line kind of := by
        rw [inExpr_local S T aliases _ line kind of (by rw [meant]; simp [mem])
          (by rw [Map.get_set_other _ _ _ _ other, Map.get_empty])] at hin
        cases hin; rfl
      subst value_is
      refine ih (at' + 1) (by omega) _ aliases _ (kept ++ [⟨name, of, v⟩]) _ _ ?_ hfollow hbound (by omega)
      exact {
        knows := agree.knows
        root_in := agree.root_in
        plain_is := by
          show seen.«plain» ++ [(⟨name, v⟩ : Named)] = _
          rw [agree.plain_is]; simp [named]
        env_is := by
          show seen.«env» ++ [(⟨name, v⟩ : Named)] = _
          rw [agree.env_is]; simp [named]
        reads := reads_snoc _ _ _ agree.reads (by rw [← agree.env_is]; exact value.symm)
        new := by
          intro q qmem
          rcases List.mem_append.mp qmem with old | new
          · exact agree.new q old
          · have : q = ⟨name, of, v⟩ := by simpa using new
            subst this
            exact look_none _ _ _ (agree.env_is ▸ free)
        done_is := by rw [agree.done_is]; simp [stays, nameExpr] }

theorem bindAll_ok (env : List Named) (kept : List Kept) (line : Int) (kind : «shapes».«Type»)
    (reads_ : Reads env kept) (at' : Int) (low : 0 ≤ at') (within : at'.toNat ≤ kept.length)
    (r : Option (List Named))
    (h : «claims».«bindAll» (kept.map (stays line kind)) (kept.map named) (env ++ (kept.take at'.toNat).map named) at'
      = some (.ok r)) : r = some (env ++ kept.map named) := by
  induction size : kept.length - at'.toNat generalizing at' with
  | zero =>
    have high : at' ≥ Trellis.length (kept.map (stays line kind)) := by
      unfold Trellis.length; simp only [List.length_map, Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«bindAll»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    subst h
    rw [List.take_of_length_le (by omega)]
  | succ k ih =>
    have small : at'.toNat < kept.length := by omega
    have high : ¬ at' ≥ Trellis.length (kept.map (stays line kind)) := by
      unfold Trellis.length; simp only [List.length_map, Int.ofNat_eq_natCast]; omega
    have high' : ¬ at' ≥ Trellis.length (kept.map named) := by
      unfold Trellis.length; simp only [List.length_map, Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    have next : (at' + 1).toNat = at'.toNat + 1 := by omega
    rw [«claims».«bindAll»] at h
    simp only [low', high, high', decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨b, hb, h⟩ := (bind_ok _ _ _).mp h
    have g := (index_ok _ _ _ hb).2
    rw [List.getElem?_map, List.getElem?_eq_getElem small] at g
    have b_is : b = stays line kind kept[at'.toNat] := (Option.some.inj g).symm
    subst b_is
    unfold stays nameExpr at h
    dsimp only at h
    obtain ⟨found, hfound, h⟩ := (bind_ok _ _ _).mp h
    have value := valueOf_reads _ kept[at'.toNat].source _ _ (show reads kept[at'.toNat].source
      («typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» kept[at'.toNat].source)) from rfl) hfound
    have says := reads_ _ _ (List.getElem?_eq_getElem small)
    rw [says] at value
    subst value
    dsimp only at h
    obtain ⟨p, hp, h⟩ := (bind_ok _ _ _).mp h
    have gp := (index_ok _ _ _ hp).2
    rw [List.getElem?_map, List.getElem?_eq_getElem small] at gp
    have p_is : p = named kept[at'.toNat] := (Option.some.inj gp).symm
    subst p_is
    have name_eq : (kept[at'.toNat].name == (named kept[at'.toNat]).«name») = true := by simp [named]
    have val_eq : (kept[at'.toNat].value == (named kept[at'.toNat]).«value») = true := by simp [named]
    rw [ite_eq_left name_eq] at h
    obtain ⟨p, hp', h⟩ := (bind_ok _ _ _).mp h
    rw [hp] at hp'
    cases hp'
    rw [val_eq] at h
    simp only [ite_true] at h
    obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ hsum
    refine ih (at' + 1) (by omega) (by omega) ?_ (by omega)
    rw [next, List.take_succ_eq_append_getElem small, List.map_append, ← List.append_assoc]
    exact h

theorem Proof.«claims».«aliasesReadOneRecord».holds : Claim.«claims».«aliasesReadOneRecord».holds := by
  intro root fields lets result line kind env claim
  unfold «claims».«aliasesReadOneRecord» at claim
  obtain ⟨clean, hclean, claim⟩ := (bind_ok _ _ _).mp claim
  cases clean with
  | false => simp [pure_ok] at claim
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at claim
  obtain ⟨followed, hfollow, claim⟩ := (bind_ok _ _ _).mp claim
  cases followed with
  | none => simp [pure_ok] at claim
  | some seen =>
  simp only [pure_bind] at claim
  obtain ⟨isAmong, hamong, claim⟩ := (bind_ok _ _ _).mp claim
  cases isAmong with
  | false => simp [pure_ok] at claim
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at claim
  have result_in : result ∈ seen.«record» := by
    have := among_ok _ _ 0 _ (by omega) hamong
    simpa using this.symm
  obtain ⟨wanted?, hwanted, claim⟩ := (bind_ok _ _ _).mp claim
  cases wanted? with
  | none => simp [pure_ok] at claim
  | some wanted =>
  simp only [pure_bind] at claim
  obtain ⟨bindings, hbindings, claim⟩ := (bind_ok _ _ _).mp claim
  have bindings_is : bindings = lets.map (theLet line kind) := by
    have each : (fun one : Let => (do
          let x ← «claims».«local» one.«of» line kind
          pure («typed».«TFieldValue».«TFieldValue» one.«name» x) : M Written))
        = fun one => pure (theLet line kind one) := by
      funext one; simp [«claims».«local», theLet, nameExpr]
    rw [map_is _ (theLet line kind) (fun one => by simp [«claims».«local», theLet, nameExpr]), pure_ok] at hbindings
    exact hbindings.symm
  subst bindings_is
  obtain ⟨last, hlast, claim⟩ := (bind_ok _ _ _).mp claim
  have last_is : last = nameExpr line kind result := by
    simp only [«claims».«local», pure_ok] at hlast
    exact hlast.symm
  subst last_is
  have plan_is : (⟨Map.empty, text "", [], Map.empty.set root fields, text ""⟩ : Plan)
      = bare Map.empty (Map.empty.set root fields) := rfl
  rw [plan_is] at claim
  obtain ⟨_, run_body⟩ := run_handled _ _ _ claim
  obtain ⟨parts, u, happly, hrest⟩ := then_ok run_body
  -- what apart gave
  rw [«split».«apart»] at happly
  obtain ⟨first, u1, hfirst, happly⟩ := then_ok happly
  have start : Agree root fields env line kind ⟨env, [], [root]⟩ Map.empty [] [] := {
    knows := by
      intro x
      rw [Map.get_empty]
      by_cases same : x = root <;> simp [same]
    root_in := by simp
    plain_is := rfl
    env_is := by simp
    reads := by intro k q got; simp at got
    new := by simp
    done_is := rfl }
  obtain ⟨aliases, kept, plan_after, agree⟩ := walk_ok _ _ root fields env line kind lets 0 (by omega)
    _ seen Map.empty [] [] first _ _ start hfollow hfirst
  simp only [pure_bind] at happly
  rw [plan_after] at happly
  obtain ⟨rest, u2, hrest', happly⟩ := then_ok happly
  have rest_is : rest = ⟨[], fields.map (fun f => nameExpr (fieldSource root line f).2.1
      (fieldSource root line f).2.2 (fieldSource root line f).1)⟩ := by
    unfold nameExpr at hrest'
    rw [«split».«apart»] at hrest'
    have records : (bare aliases (Map.empty.set root fields)).records = Map.empty.set root fields := rfl
    have meant : «split».«meant» (bare aliases (Map.empty.set root fields)) result = pure root := by
      rw [meant_knows root seen.«record» aliases _ agree.knows]; simp [result_in]
    have lifted : (liftM (pure root : M Text) : E (Unit × Unit) (Empty ⊕ Empty) Text) = pure root := by
      funext s; rfl
    simp only [meant, records, Map.get_set_self, lifted, pure_bind] at hrest'
    obtain ⟨names, w, hf, hrest'⟩ := then_ok hrest'
    cases hrest'
    have are := fieldNames_ok _ _ _ 0 [] _ (by omega) (lifted_ok hf)
    simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at are
    rw [are]
    congr 1
    apply List.map_congr_left
    rintro ⟨f, k⟩ _
    rfl
  subst rest_is
  cases happly
  dsimp only at hrest
  -- the claim's side
  obtain ⟨hw, hthere⟩ := fieldValues_ok root line _ _ 0 [] _ (by omega) hwanted
  simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at hw hthere
  have len : (Trellis.length (first.«bindings» ++ []) == Trellis.length seen.«plain») = true := by
    rw [agree.done_is, agree.plain_is]; simp [Trellis.length]
  rw [len] at hrest
  simp only [ite_true] at hrest
  obtain ⟨given, u3, hgives, hrest⟩ := then_ok hrest
  have : given = false := by cases hrest; rfl
  subst this
  have h := lifted_ok hgives
  unfold «claims».«gives» at h
  simp only [bind_pure, pure_bind, List.append_nil] at h
  rw [agree.done_is, agree.plain_is] at h
  obtain ⟨after, hafter, h⟩ := (bind_ok _ _ _).mp h
  have bound := bindAll_ok env kept line kind agree.reads 0 (by omega) (by simp) after (by simpa using hafter)
  subst bound
  dsimp only at h
  have count : (Trellis.length (fields.map (fun f => nameExpr (fieldSource root line f).2.1
      (fieldSource root line f).2.2 (fieldSource root line f).1)) == Trellis.length wanted) = true := by
    rw [hw]; simp [Trellis.length]
  rw [count] at h
  simp only [ite_true] at h
  have right := each_ok _ wanted (env ++ kept.map named) 0 false (by omega) (by rw [hw]; simp) ?_ h
  · cases right
  intro i e gote
  rw [List.getElem?_map] at gote
  obtain ⟨f, gotf, rfl⟩ := Option.map_eq_some_iff.mp gote
  have fmem := List.mem_of_getElem? gotf
  obtain ⟨v, found⟩ := hthere f fmem
  refine ⟨v, by rw [hw, List.getElem?_map, gotf]; simp [found], fun r hr => ?_⟩
  have := valueOf_reads _ (fieldSource root line f).1 _ _ (show reads (fieldSource root line f).1
    (nameExpr (fieldSource root line f).2.1 (fieldSource root line f).2.2 (fieldSource root line f).1) from rfl) hr
  rw [this, look_past]
  · exact found
  intro b bmem same
  obtain ⟨q, qmem, rfl⟩ := List.mem_map.mp bmem
  have gone := agree.new q qmem
  rw [show (named q).«name» = q.name from rfl] at same
  rw [same, found] at gone
  cases gone
