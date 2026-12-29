import Model
/-!
A turn of a function that `split` made a loop keeps its arguments: whatever
records are passed as their fields, the new names hold, in order, what the
arguments held, and only new names are passed.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Trellis

abbrev TE := «typed».«TExpr»
abbrev Written := «typed».«TFieldValue»
abbrev Field := «shapes».«Field»
abbrev Named := «record name value» Text Text
abbrev Parts := «record bindings values» (List Written) (List TE)
abbrev Records := Map Text (List Field)
abbrev Plan := «record aliases id params records worker» (Map Text Text) Text (List Text) Records Text

def writtenName : Written → Text | .«TFieldValue» name _ => name
def writtenValue : Written → TE | .«TFieldValue» _ value => value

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

def part (number : Int) (field : Text) : Text := ((text "#s" ++ ofInt number) ++ text ".") ++ field

def source (w : Written) : Text :=
  match writtenValue w with
  | .«TExpr» _ _ _ (.«TLocal» name) => name
  | _ => []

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

abbrev Held := «record fields name» (List Field) Text
abbrev Item := Text × Text × Int × «shapes».«Type»

def nameExpr (line : Int) (kind : «shapes».«Type») (name : Text) : TE :=
  «typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» name)

def bindOf (t : Item) : Written := .«TFieldValue» t.1 (nameExpr t.2.2.1 t.2.2.2 t.2.1)
def passOf (t : Item) : TE := nameExpr t.2.2.1 t.2.2.2 t.1
def srcOf (t : Item) : TE := nameExpr t.2.2.1 t.2.2.2 t.2.1

/-- The names `each` gives what it binds, from the number `k` on. -/
def tag (name : Text) : Int → List (Text × Int × «shapes».«Type») → List Item
  | _, [] => []
  | k, v :: rest => (name ++ ofInt k, v.1, v.2.1, v.2.2) :: tag name (k + 1) rest

def lookFields (held : List Held) (name : Text) : Option (List Field) :=
  (held.reverse.find? (fun h => h.«name» == name)).map (·.«fields»)

theorem fieldsOf_ok (held : List Held) (name : Text) (at' : Int) (r : Option (List Field))
    (high : at' < Trellis.length held)
    (h : «claims».«fieldsOf» held name at' = some (.ok r)) : r = lookFields (held.take (at' + 1).toNat) name := by
  induction size : (at' + 1).toNat generalizing at' with
  | zero =>
    have low : at' < 0 := by omega
    rw [«claims».«fieldsOf»] at h
    simp only [low, decide_true, ite_true, pure_bind, pure_ok] at h
    subst h; simp [lookFields]
  | succ k ih =>
    have low : ¬ at' < 0 := by omega
    have high' : ¬ at' ≥ Trellis.length held := by omega
    rw [«claims».«fieldsOf»] at h
    simp only [low, high', decide_false, Bool.false_eq_true, ite_false, pure_bind] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨_, got⟩ := index_ok _ _ _ hhere
    have place : at'.toNat = k := by omega
    rw [place] at got
    obtain ⟨small, same⟩ := List.getElem?_eq_some_iff.mp got
    have snoc : held.take (k + 1) = held.take k ++ [here] := by
      rw [← same, List.take_succ_eq_append_getElem small]
    rw [snoc]
    unfold lookFields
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
      simpa [lookFields] using this
    · simp only [e, ite_true] at h
      obtain ⟨again, hagain, h⟩ := (bind_ok _ _ _).mp h
      rw [hhere] at hagain
      cases hagain
      rw [pure_ok] at h
      subst h; rfl

theorem fieldsOf_all (held : List Held) (name : Text) (at' : Int) (r : Option (List Field))
    (last : Trellis.sub (Trellis.length held) 1 = some (.ok at'))
    (h : «claims».«fieldsOf» held name at' = some (.ok r)) : r = lookFields held name := by
  have place : at' = Trellis.length held - 1 := by
    unfold Trellis.sub at last
    exact ((checked_eq_ok _ _).mp last).2.symm
  have len : Trellis.length held = (held.length : Int) := rfl
  rw [fieldsOf_ok held name at' r (by omega) h, List.take_of_length_le (by omega)]

theorem records_get (held : List Held) (records : Records) (name : Text) :
    (held.foldl (fun found one => found.set one.«name» one.«fields») records).get name
      = (lookFields held name).or (records.get name) := by
  induction held generalizing records with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons, ih]
    unfold lookFields
    rw [List.reverse_cons, List.find?_append]
    cases rest.reverse.find? (fun h => h.«name» == name) with
    | some x => rfl
    | none =>
      simp only [Option.map_none, Option.none_or, List.find?_cons, List.find?_nil]
      by_cases same : name = a.«name»
      · subst same; simp [Map.get_set_self]
      · have : (a.«name» == name) = false := by simpa using fun h => same h.symm
        rw [Map.get_set_other _ _ _ _ same, this]
        rfl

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

theorem numbered_ok (name : Text) (vs : List (Text × Int × «shapes».«Type»)) (at' : Int)
    (done out : List Text) (low : 0 ≤ at')
    (h : «claims».«numbered» name (vs.length : Int) at' done = some (.ok out)) :
    out = done ++ (tag name at' (vs.drop at'.toNat)).map (·.1) := by
  induction size : vs.length - at'.toNat generalizing at' done with
  | zero =>
    have high : at' ≥ (vs.length : Int) := by omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«numbered»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]
    simp [tag]
  | succ k ih =>
    have high : ¬ at' ≥ (vs.length : Int) := by omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«numbered»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ hsum
    have next : (at' + 1).toNat = at'.toNat + 1 := by omega
    have small : at'.toNat < vs.length := by omega
    have := ih (at' + 1) _ (by omega) h (by omega)
    rw [this, next, List.drop_eq_getElem_cons small]
    simp [tag]

theorem each_names {σ ε : Type} (name : Text) (vs : List (Text × Int × «shapes».«Type»)) (at' : Int)
    (done parts : Parts) (low : 0 ≤ at')
    (h : «split».«each» done name (vs.map (fun v => nameExpr v.2.1 v.2.2 v.1)) at' = some (.ok parts)) :
    parts.«bindings» = done.«bindings» ++ (tag name at' (vs.drop at'.toNat)).map bindOf ∧
    parts.«values» = done.«values» ++ (tag name at' (vs.drop at'.toNat)).map passOf := by
  induction size : vs.length - at'.toNat generalizing at' done with
  | zero =>
    have high : at' ≥ Trellis.length (vs.map (fun v => nameExpr v.2.1 v.2.2 v.1)) := by
      unfold Trellis.length; simp only [List.length_map, Int.ofNat_eq_natCast]; omega
    rw [«split».«each»] at h
    simp only [high, decide_true, ite_true, pure_bind, bind_pure, pure_ok] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]
    simp [tag]
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length (vs.map (fun v => nameExpr v.2.1 v.2.2 v.1)) := by
      unfold Trellis.length; simp only [List.length_map, Int.ofNat_eq_natCast]; omega
    rw [«split».«each»] at h
    simp only [high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    have got := (index_ok _ _ _ hhere).2
    have small : at'.toNat < vs.length := by omega
    have is : here = nameExpr vs[at'.toNat].2.1 vs[at'.toNat].2.2 vs[at'.toNat].1 := by
      rw [List.getElem?_map, List.getElem?_eq_getElem small] at got
      exact (Option.some.inj got).symm
    subst is
    unfold nameExpr at h
    dsimp only at h
    obtain ⟨again, hagain, h⟩ := (bind_ok _ _ _).mp h
    have same : again = nameExpr vs[at'.toNat].2.1 vs[at'.toNat].2.2 vs[at'.toNat].1 :=
      Except.ok.inj (Option.some.inj (hagain.symm.trans hhere))
    subst same
    obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ hsum
    have next : (at' + 1).toNat = at'.toNat + 1 := by omega
    obtain ⟨one, two⟩ := ih (at' + 1) _ (by omega) h (by omega)
    rw [next] at one two
    rw [one, two, List.drop_eq_getElem_cons small]
    simp [tag, bindOf, passOf, nameExpr]

theorem fold_is {α β : Type} (f : β → α → M β) (g : β → α → β) (same : ∀ s a, f s a = pure (g s a))
    (list : List α) (start : β) : fold (m := M) list start f = pure (list.foldl g start) := by
  have : f = fun s a => pure (g s a) := funext fun s => funext (same s)
  subst this
  exact List.foldlM_pure

def thePlan (params : List Text) (records : Records) : Plan := ⟨Map.empty, text "", params, records, text "loop"⟩

theorem meant_plain (params : List Text) (records : Records) (name : Text) :
    «split».«meant» (thePlan params records) name = pure name := by
  simp [«split».«meant», thePlan, Map.get_empty]

/-- A name that is not held as fields is passed as it is. -/
theorem inExpr_local {σ ε : Type} (S : «split».«Splitting».Ops σ ε) (T : «types».«Types».Ops σ ε)
    (params : List Text) (records : Records) (line : Int) (kind : «shapes».«Type») (name : Text)
    (free : records.get name = none) :
    «split».«inExpr» S T (thePlan params records) (nameExpr line kind name) false false
      = pure (nameExpr line kind name) := by
  unfold nameExpr
  have the : (thePlan params records).records = records := rfl
  have lifted : (liftM (pure name : M Text) : E σ ε Text) = pure name := by funext s; rfl
  rw [«split».«inExpr»]
  dsimp only
  simp only [Bool.false_eq_true, ite_false, pure_bind, bind_pure]
  rw [«split».«inNode».eq_def]
  dsimp only
  simp [meant_plain, the, free, lifted]

/-- The name `again` binds under for the parameter at `at'`. -/
def stem (number at' : Int) : Text := ((text "#s" ++ ofInt number) ++ text ".") ++ ofInt at'

/-- What one turn of the loop binds, passes and expects for the parameters from `at'` on. -/
theorem turn_ok {σ ε : Type} (S : «split».«Splitting».Ops σ ε) (T : «types».«Types».Ops σ ε)
    (params args : List Text) (held : List Held) (records : Records) (env : List Named)
    (line number : Int) (kind : «shapes».«Type»)
    (is : ∀ name, records.get name = lookFields held name)
    (long : args.length = params.length)
    (at' : Int) (done out : Parts) (wdone wanted ndone made : List Text) (low : 0 ≤ at') (s t : σ)
    (harg : «split».«arguments» S T (thePlan params records) (args.map (nameExpr line kind)) number at' done s
      = some (.ok out, t))
    (hexp : «claims».«expected» params args held env at' wdone = some (.ok (some wanted)))
    (hnames : «claims».«names» params held number at' ndone = some (.ok made)) :
    ∃ items : List Item,
      out.«bindings» = done.«bindings» ++ items.map bindOf ∧
      out.«values» = done.«values» ++ items.map passOf ∧
      wanted = wdone ++ items.map (fun i => (look env i.2.1).getD []) ∧
      made = ndone ++ items.map (·.1) ∧
      (∀ i ∈ items, ∃ v, look env i.2.1 = some v) ∧
      (∀ i ∈ items, ∃ rest, i.1 = (text "#s" ++ ofInt number ++ text ".") ++ rest) := by
  induction size : args.length - at'.toNat generalizing at' done out wdone ndone s t with
  | zero =>
    have high : at' ≥ Trellis.length (args.map (nameExpr line kind)) := by
      unfold Trellis.length; simp only [List.length_map, Int.ofNat_eq_natCast]; omega
    have high' : at' ≥ Trellis.length args := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have high'' : at' ≥ Trellis.length params := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«split».«arguments»] at harg
    simp only [high, decide_true, ite_true, pure_bind, bind_pure] at harg
    cases harg
    rw [«claims».«expected»] at hexp
    simp only [low', high', decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at hexp
    cases hexp
    rw [«claims».«names»] at hnames
    simp only [low', high'', decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at hnames
    cases hnames
    exact ⟨[], by simp⟩
  | succ k ih =>
    have small : at'.toNat < args.length := by omega
    have high : ¬ at' ≥ Trellis.length (args.map (nameExpr line kind)) := by
      unfold Trellis.length; simp only [List.length_map, Int.ofNat_eq_natCast]; omega
    have high' : ¬ at' ≥ Trellis.length args := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have high'' : ¬ at' ≥ Trellis.length params := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    have next : (at' + 1).toNat = at'.toNat + 1 := by omega
    -- the claim's side
    rw [«claims».«expected»] at hexp
    simp only [low', high', high'', decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at hexp
    obtain ⟨param, hparam, hexp⟩ := (bind_ok _ _ _).mp hexp
    obtain ⟨last, hlast, hexp⟩ := (bind_ok _ _ _).mp hexp
    obtain ⟨fieldsP, hfp, hexp⟩ := (bind_ok _ _ _).mp hexp
    have fp := fieldsOf_all _ _ _ _ hlast hfp
    rw [«claims».«names»] at hnames
    simp only [low', high'', decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at hnames
    obtain ⟨param', hparam', hnames⟩ := (bind_ok _ _ _).mp hnames
    rw [hparam] at hparam'; cases hparam'
    obtain ⟨last', hlast', hnames⟩ := (bind_ok _ _ _).mp hnames
    rw [hlast] at hlast'; cases hlast'
    obtain ⟨fieldsP', hfp', hnames⟩ := (bind_ok _ _ _).mp hnames
    rw [hfp] at hfp'; cases hfp'
    -- the compiler's side
    rw [«split».«arguments»] at harg
    simp only [high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at harg
    obtain ⟨param'', u1, hp, harg⟩ := then_ok harg
    have : param'' = param := by
      have h := lifted_ok hp
      change Trellis.index params at' = _ at h
      rw [hparam] at h; cases h; rfl
    subst this
    obtain ⟨step, u2, hstep, harg⟩ := then_ok harg
    obtain ⟨sum, u3, hsum, harg⟩ := then_ok harg
    cases add_ok _ _ _ (lifted_ok hsum)
    have get : (thePlan params records).records.get param'' = lookFields held param'' := is _
    rw [get, ← fp] at hstep
    have argis : ∀ e u v, (liftM (Trellis.index (args.map (nameExpr line kind)) at') : E σ ε TE) u = some (.ok e, v)
        → Trellis.index args at' = some (.ok args[at'.toNat]) ∧ e = nameExpr line kind args[at'.toNat] := by
      intro e u v h
      have g := index_ok _ _ _ (lifted_ok h)
      rw [List.getElem?_map, List.getElem?_eq_getElem small] at g
      refine ⟨?_, (Option.some.inj g.2).symm⟩
      unfold Trellis.index
      rw [ite_eq_right low', List.getElem?_eq_getElem small]
      rfl
    -- one parameter, then the rest
    have finish : ∀ (items : List Item) (here hn : List Text),
        step.«bindings» = done.«bindings» ++ items.map bindOf →
        step.«values» = done.«values» ++ items.map passOf →
        here = wdone ++ items.map (fun i => (look env i.2.1).getD []) →
        hn = ndone ++ items.map (·.1) →
        (∀ i ∈ items, ∃ v, look env i.2.1 = some v) →
        (∀ i ∈ items, ∃ rest, i.1 = (text "#s" ++ ofInt number ++ text ".") ++ rest) →
        «claims».«expected» params args held env (at' + 1) here = some (.ok (some wanted)) →
        «claims».«names» params held number (at' + 1) hn = some (.ok made) →
        ∃ items : List Item,
          out.«bindings» = done.«bindings» ++ items.map bindOf ∧
          out.«values» = done.«values» ++ items.map passOf ∧
          wanted = wdone ++ items.map (fun i => (look env i.2.1).getD []) ∧
          made = ndone ++ items.map (·.1) ∧
          (∀ i ∈ items, ∃ v, look env i.2.1 = some v) ∧
          (∀ i ∈ items, ∃ rest, i.1 = (text "#s" ++ ofInt number ++ text ".") ++ rest) := by
      intro items here hn b v w n there new e m
      obtain ⟨rest, rb, rv, rw', rn, rthere, rnew⟩ := ih (at' + 1) step out here hn (by omega) _ _ harg e m (by omega)
      exact ⟨items ++ rest, by rw [rb, b]; simp, by rw [rv, v]; simp, by rw [rw', w]; simp,
        by rw [rn, n]; simp,
        fun i mem => (List.mem_append.mp mem).elim (there i) (rthere i),
        fun i mem => (List.mem_append.mp mem).elim (new i) (rnew i)⟩
    have argGet : ∀ a, Trellis.index args at' = some (.ok a) → a = args[at'.toNat] := by
      intro a h
      have g := (index_ok _ _ _ h).2
      rw [List.getElem?_eq_getElem small] at g
      exact (Option.some.inj g).symm
    cases fieldsP with
    | some fields =>
      dsimp only at hexp hnames hstep
      -- what is expected
      obtain ⟨here, hhere, hexp⟩ := (bind_ok _ _ _).mp hexp
      obtain ⟨a, ha, hhere⟩ := (bind_ok _ _ _).mp hhere
      cases argGet a ha
      obtain ⟨last2, hlast2, hhere⟩ := (bind_ok _ _ _).mp hhere
      obtain ⟨fieldsA, hfa, hhere⟩ := (bind_ok _ _ _).mp hhere
      have fa := fieldsOf_all _ _ _ _ hlast2 hfa
      cases fieldsA with
      | none => dsimp only at hhere; cases hhere; cases hexp
      | some other =>
      dsimp only at hhere
      obtain ⟨a', ha', hhere⟩ := (bind_ok _ _ _).mp hhere
      cases argGet a' ha'
      cases here with
      | none => cases hexp
      | some here =>
      dsimp only at hexp
      obtain ⟨sum', hsum', hexp⟩ := (bind_ok _ _ _).mp hexp
      cases add_ok _ _ _ hsum'
      obtain ⟨hw, hthere⟩ := fieldValues_ok _ line _ _ 0 _ _ (by omega) hhere
      simp only [Int.toNat_zero, List.drop_zero] at hw hthere
      -- the names
      obtain ⟨hn, hhn, hnames⟩ := (bind_ok _ _ _).mp hnames
      obtain ⟨sum'', hsum'', hnames⟩ := (bind_ok _ _ _).mp hnames
      cases add_ok _ _ _ hsum''
      -- what the compiler binds
      obtain ⟨arg, u7, harg', hstep⟩ := then_ok hstep
      cases (argis _ _ _ harg').2
      obtain ⟨parts, u5, hparts, hstep⟩ := then_ok hstep
      have hpassed := hstep
      unfold nameExpr at hparts
      rw [«split».«apart»] at hparts
      have the : (thePlan params records).records = records := rfl
      have found : records.get args[at'.toNat] = some other := by rw [is, ← fa]
      have lifted : (liftM (pure args[at'.toNat] : M Text) : E σ ε Text) = pure args[at'.toNat] := by funext s; rfl
      simp only [meant_plain, the, found, lifted, pure_bind] at hparts
      obtain ⟨names, u8, hf, hparts⟩ := then_ok hparts
      cases hparts
      have are := fieldNames_ok _ _ _ 0 [] _ (by omega) (lifted_ok hf)
      simp only [Int.toNat_zero, List.drop_zero, List.nil_append] at are
      let vs := fields.map (fieldSource args[at'.toNat] line)
      have are' : names = vs.map (fun v => nameExpr v.2.1 v.2.2 v.1) := by
        rw [are]; simp only [vs, List.map_map]
        apply List.map_congr_left
        rintro ⟨f, k'⟩ _; rfl
      have pa := lifted_ok hpassed
      unfold «split».«passedApart» at pa
      simp only [pure_bind, bind_pure, List.append_nil] at pa
      rw [are'] at pa
      obtain ⟨pb, pv⟩ := each_names (σ := σ) (ε := ε) _ vs 0 _ _ (by omega) pa
      simp only [Int.toNat_zero, List.drop_zero] at pb pv
      have count : Trellis.length fields = (vs.length : Int) := by simp [vs, Trellis.length]
      rw [count] at hhn
      have nm := numbered_ok _ vs 0 _ _ (by omega) hhn
      simp only [Int.toNat_zero, List.drop_zero] at nm
      have tagged : ∀ (p : Text) (l : List (Text × Int × «shapes».«Type»)) (j : Int),
          ∀ i ∈ tag p j l, (∃ m, i.1 = p ++ m) ∧ ∃ v ∈ l, i.2.1 = v.1 := by
        intro p l
        induction l with
        | nil => intro j i mem; cases mem
        | cons a rest ih' =>
          intro j i mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨⟨_, rfl⟩, a, by simp, rfl⟩
          · obtain ⟨m, v, vm, e⟩ := ih' _ i mem
            exact ⟨m, v, List.mem_cons_of_mem _ vm, e⟩
      have looked : ∀ (p : Text) (l : List (Text × Int × «shapes».«Type»)) (j : Int),
          (tag p j l).map (fun i => (look env i.2.1).getD []) = l.map (fun v => (look env v.1).getD []) := by
        intro p l
        induction l with
        | nil => intro j; rfl
        | cons a rest ih' => intro j; simp [tag, ih']
      refine finish (tag (stem number at' ++ text ".") 0 vs) _ _ ?_ ?_ ?_ ?_ ?_ ?_ hexp hnames
      · exact pb
      · exact pv
      · rw [hw, looked]; simp [vs]
      · rw [nm]; rfl
      · intro i mem
        obtain ⟨_, v, vm, e⟩ := tagged _ _ _ i mem
        obtain ⟨f, fm, rfl⟩ := List.mem_map.mp vm
        rw [e]; exact hthere f fm
      · intro i mem
        obtain ⟨⟨m, e⟩, _⟩ := tagged _ _ _ i mem
        exact ⟨ofInt at' ++ (text "." ++ m), by rw [e]; simp [stem]⟩
    | none =>
      dsimp only at hexp hnames hstep
      obtain ⟨here, hhere, hexp⟩ := (bind_ok _ _ _).mp hexp
      obtain ⟨a, ha, hhere⟩ := (bind_ok _ _ _).mp hhere
      cases argGet a ha
      obtain ⟨last2, hlast2, hhere⟩ := (bind_ok _ _ _).mp hhere
      obtain ⟨fieldsA, hfa, hhere⟩ := (bind_ok _ _ _).mp hhere
      have fa := fieldsOf_all _ _ _ _ hlast2 hfa
      cases fieldsA with
      | some other => dsimp only at hhere; cases hhere; cases hexp
      | none =>
      dsimp only at hhere
      obtain ⟨a', ha', hhere⟩ := (bind_ok _ _ _).mp hhere
      cases argGet a' ha'
      obtain ⟨last3, hlast3, hhere⟩ := (bind_ok _ _ _).mp hhere
      obtain ⟨found, hfound, hhere⟩ := (bind_ok _ _ _).mp hhere
      have isv := lookUp_at _ _ _ _ hlast3 hfound
      cases found with
      | none => dsimp only at hhere; cases hhere; cases hexp
      | some v =>
      dsimp only at hhere
      cases hhere
      dsimp only at hexp
      obtain ⟨sum', hsum', hexp⟩ := (bind_ok _ _ _).mp hexp
      cases add_ok _ _ _ hsum'
      obtain ⟨hn, hhn, hnames⟩ := (bind_ok _ _ _).mp hnames
      obtain ⟨sum'', hsum'', hnames⟩ := (bind_ok _ _ _).mp hnames
      cases add_ok _ _ _ hsum''
      obtain ⟨arg, u7, harg', hstep⟩ := then_ok hstep
      cases (argis _ _ _ harg').2
      obtain ⟨e, u6, hin, hstep⟩ := then_ok hstep
      have hpassed := hstep
      have free : records.get args[at'.toNat] = none := by rw [is, ← fa]
      rw [inExpr_local S T params records line kind _ free] at hin
      cases hin
      let vs : List (Text × Int × «shapes».«Type») := [(args[at'.toNat], line, kind)]
      have pa := lifted_ok hpassed
      change «split».«each» done (stem number at') (vs.map (fun v => nameExpr v.2.1 v.2.2 v.1)) 0 = _ at pa
      obtain ⟨pb, pv⟩ := each_names (σ := σ) (ε := ε) _ vs 0 _ _ (by omega) pa
      simp only [Int.toNat_zero, List.drop_zero] at pb pv
      have nm := numbered_ok (stem number at') vs 0 _ _ (by omega) hhn
      simp only [Int.toNat_zero, List.drop_zero] at nm
      refine finish (tag (stem number at') 0 vs) _ _ pb pv ?_ nm ?_ ?_ hexp hnames
      · simp [vs, tag, ← isv]
      · intro i mem
        simp only [vs, tag, List.mem_singleton] at mem
        subst mem; exact ⟨v, isv.symm⟩
      · intro i mem
        simp only [vs, tag, List.mem_singleton] at mem
        subst mem
        exact ⟨ofInt at' ++ ofInt 0, by simp [stem]⟩

theorem starts_prefix (start rest : Text) (r : Bool)
    (h : «standard/string».«startsWith» (start ++ rest) start = some (.ok r)) : r = true := by
  unfold «standard/string».«startsWith» at h
  have long : Trellis.length start ≤ Trellis.length (start ++ rest) := by
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast, List.length_append]; omega
  simp only [long, decide_true, ite_true, pure_bind, bind_pure] at h
  exact matches_start _ _ 0 _ (by omega)
    (by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega) h

theorem passesNew_ok (items : List Item) (start : Text)
    (all : ∀ i ∈ items, ∃ rest, i.1 = start ++ rest)
    (at' : Int) (r : Bool) (low : 0 ≤ at')
    (h : «claims».«passesNew» (items.map passOf) start at' = some (.ok r)) : r = true := by
  induction size : items.length - at'.toNat generalizing at' with
  | zero =>
    have high : at' ≥ Trellis.length (items.map passOf) := by
      unfold Trellis.length; simp only [List.length_map, Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«passesNew»] at h
    simp only [low', high, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_pure, pure_ok] at h
    exact h.symm
  | succ k ih =>
    have high : ¬ at' ≥ Trellis.length (items.map passOf) := by
      unfold Trellis.length; simp only [List.length_map, Int.ofNat_eq_natCast]; omega
    have low' : ¬ at' < 0 := by omega
    rw [«claims».«passesNew»] at h
    simp only [low', high, decide_false, Bool.false_eq_true, ite_false, pure_bind, bind_pure] at h
    obtain ⟨here, hhere, h⟩ := (bind_ok _ _ _).mp h
    have mem := List.mem_of_getElem? (index_ok _ _ _ hhere).2
    obtain ⟨i, imem, rfl⟩ := List.mem_map.mp mem
    obtain ⟨new, hnew, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨rest, is⟩ := all i imem
    have yes : new = true := by
      unfold «claims».«isNew» passOf nameExpr at hnew
      simp only [bind_pure, pure_bind] at hnew
      rw [is] at hnew
      exact starts_prefix _ _ _ hnew
    subst yes
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨sum, hsum, h⟩ := (bind_ok _ _ _).mp h
    cases add_ok _ _ _ hsum
    exact ih (at' + 1) (by omega) h (by omega)

def sourceName : Written → Text
  | .«TFieldValue» _ («typed».«TExpr».«TExpr» _ _ _ («typed».«TNode».«TLocal» n)) => n
  | _ => text ""

theorem gives_items (items : List Item) (env : List Named) (b : Bool)
    (held : ∀ i ∈ items, ∃ v, look env i.2.1 = some v)
    (apart : ∀ i ∈ items, ∀ j ∈ items, i.1 ≠ j.2.1)
    (once : (items.map (·.1)).Nodup)
    (h : «claims».«gives» (items.map bindOf) (items.map passOf)
      (items.map (fun i => (look env i.2.1).getD [])) env = some (.ok b)) : b = true := by
  unfold «claims».«gives» at h
  simp only [bind_pure, pure_bind] at h
  obtain ⟨after, hafter, h⟩ := (bind_ok _ _ _).mp h
  have read : ∀ w ∈ items.map bindOf, reads (sourceName w) (writtenValue w) := by
    intro w mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact rfl
  have held' : ∀ w ∈ items.map bindOf, ∃ v, look env (sourceName w) = some v := by
    intro w mem
    obtain ⟨i, imem, rfl⟩ := List.mem_map.mp mem
    exact held i imem
  have apart' : ∀ w ∈ items.map bindOf, ∀ x ∈ items.map bindOf, writtenName x ≠ sourceName w := by
    intro w mem x xmem
    obtain ⟨i, imem, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, jmem, rfl⟩ := List.mem_map.mp xmem
    exact apart j jmem i imem
  have bound : after = some (env ++ items.map (fun i => ⟨i.1, (look env i.2.1).getD []⟩)) := by
    have := bindAll_ok env (items.map bindOf) sourceName read held' apart' 0 [] after (by omega)
      (by simp) (by simpa using hafter)
    rw [this]
    simp only [List.append_nil, Int.toNat_zero, List.drop_zero, List.map_map]
    rfl
  subst bound
  dsimp only at h
  have same : (Trellis.length (items.map passOf) ==
      Trellis.length (items.map (fun i => (look env i.2.1).getD []))) = true := by
    simp [Trellis.length]
  rw [same] at h
  simp only [ite_true, bind_pure] at h
  refine each_ok _ _ _ 0 b (by omega) (by simp) ?_ h
  intro n e gote
  rw [List.getElem?_map] at gote
  obtain ⟨i, goti, rfl⟩ := Option.map_eq_some_iff.mp gote
  have imem := List.mem_of_getElem? goti
  refine ⟨(look env i.2.1).getD [], by rw [List.getElem?_map, goti]; rfl, fun r hr => ?_⟩
  have := valueOf_reads (passOf i) i.1 _ r (show reads i.1 (passOf i) from rfl) hr
  rw [this]
  have mem : (⟨i.1, (look env i.2.1).getD []⟩ : Named) ∈
      items.map (fun i => (⟨i.1, (look env i.2.1).getD []⟩ : Named)) :=
    List.mem_map.mpr ⟨i, imem, rfl⟩
  refine look_held env _ _ mem ?_
  have names : (items.map (fun i => (⟨i.1, (look env i.2.1).getD []⟩ : Named))).map (·.«name»)
      = items.map (·.1) := by
    simp only [List.map_map]; rfl
  rw [names]; exact once

theorem Proof.«claims».«turnKeepsArguments».holds : Claim.«claims».«turnKeepsArguments».holds := by
  intro params args held line kind number env claim
  unfold «claims».«turnKeepsArguments» at claim
  by_cases long : ¬ Trellis.length args = Trellis.length params
  · have : (Trellis.length args != Trellis.length params) = true := by simpa using long
    simp [this, pure_ok] at claim
  replace long := Decidable.not_not.mp long
  have same : (Trellis.length args != Trellis.length params) = false := by simpa using long
  simp only [same, Bool.false_eq_true, ite_false, pure_bind] at claim
  have long' : args.length = params.length := by
    unfold Trellis.length at long; simp only [Int.ofNat_eq_natCast] at long; omega
  obtain ⟨clean, hclean, claim⟩ := (bind_ok _ _ _).mp claim
  cases clean with
  | false => simp [pure_ok] at claim
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at claim
  obtain ⟨expected, hexpected, claim⟩ := (bind_ok _ _ _).mp claim
  cases expected with
  | none => simp [pure_ok] at claim
  | some wanted =>
  simp only [pure_bind] at claim
  obtain ⟨made, hmade, claim⟩ := (bind_ok _ _ _).mp claim
  obtain ⟨once, honce, claim⟩ := (bind_ok _ _ _).mp claim
  cases once with
  | false => simp [pure_ok] at claim
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at claim
  obtain ⟨records, hrecords, claim⟩ := (bind_ok _ _ _).mp claim
  obtain ⟨passed, hpassed, claim⟩ := (bind_ok _ _ _).mp claim
  have records_is : records = held.foldl (fun found one => found.set one.«name» one.«fields») Map.empty := by
    rw [show (fold (m := M) held (Map.empty : Records) (fun found one => do
          pure (Map.set found one.«name» one.«fields»)))
        = pure (held.foldl (fun found one => found.set one.«name» one.«fields») Map.empty) from
          fold_is _ (fun found one => found.set one.«name» one.«fields») (fun _ _ => rfl) held Map.empty, pure_ok] at hrecords
    exact hrecords.symm
  have passed_is : passed = args.map (nameExpr line kind) := by
    have each : (fun name => (pure («typed».«TExpr».«TExpr» line kind none («typed».«TNode».«TLocal» name)) : M TE))
        = fun name => pure (nameExpr line kind name) := rfl
    rw [each, map_is _ (nameExpr line kind) (fun _ => rfl), pure_ok] at hpassed
    exact hpassed.symm
  subst passed_is
  have is : ∀ name, records.get name = lookFields held name := by
    intro name
    rw [records_is, records_get, Map.get_empty, Option.or_none]
  have plan_is : (⟨Map.empty, text "", params, records, text "loop"⟩ : Plan) = thePlan params records := rfl
  rw [plan_is] at claim
  obtain ⟨_, run_body⟩ := run_handled _ _ _ claim
  obtain ⟨effects, u0, _, run_body⟩ := then_ok run_body
  obtain ⟨node, u, hagain, hrest⟩ := then_ok run_body
  rw [«split».«again»] at hagain
  obtain ⟨_, u1, _, hagain⟩ := then_ok hagain
  obtain ⟨n, v, hn, hagain⟩ := then_ok hagain
  have number_is : n = number := by cases hn; rfl
  rw [number_is] at hagain
  simp only [pure_bind] at hagain
  obtain ⟨parts, w, harg, hagain⟩ := then_ok hagain
  cases hagain
  obtain ⟨items, hb, hv, hw, hm, hheld, hnew⟩ := turn_ok _ _ params args held records env line number kind is long'
    0 _ parts [] wanted [] made (by omega) _ _ harg hexpected hmade
  simp only [List.nil_append] at hb hv hw hm
  dsimp only at hrest
  -- the names bound are new, and no name in scope is
  have clean : ∀ one ∈ env, «standard/string».«startsWith» one.«name» (text "#") = some (.ok false) := by
    intro one mem
    have h := all_ok _ _ hclean one mem
    simp only [bind_ok, pure_ok] at h
    obtain ⟨b, hb, h⟩ := h
    cases b
    · exact hb
    · cases h
  have nodup : (items.map (·.1)).Nodup := by
    rw [← hm]; simpa using differ_ok _ 0 (by omega) honce
  have apart : ∀ i ∈ items, ∀ j ∈ items, i.1 ≠ j.2.1 := by
    intro i imem j jmem same
    obtain ⟨rest, is⟩ := hnew i imem
    obtain ⟨v, found⟩ := hheld j jmem
    unfold look at found
    cases e : env.reverse.find? (fun b => b.«name» == j.2.1) with
    | none => rw [e] at found; cases found
    | some b =>
      have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some e)
      have name : b.«name» = j.2.1 := by simpa using List.find?_some e
      exact unheld env b mem clean number rest (by rw [name, ← same, is]; rfl)
  have right : ∀ b : Bool, «claims».«gives» parts.«bindings» parts.«values» wanted env = some (.ok b) → b = true := by
    intro b h
    rw [hb, hv, hw] at h
    exact gives_items items env b hheld apart nodup h
  have part_at : ∀ i ∈ items, ∃ rest, i.1 = (text "#s" ++ ofInt number ++ text ".") ++ rest := hnew
  have worker : ((thePlan params records).worker == text "loop") = true := by simp [thePlan]
  rw [ite_eq_left worker] at hrest
  obtain ⟨new, u2, hbound, hrest⟩ := then_ok hrest
  have new_is : new = true := by
    refine bindsNew_ok _ _ ?_ 0 _ (by omega) (lifted_ok hbound)
    intro b mem
    rw [hb] at mem
    obtain ⟨i, imem, rfl⟩ := List.mem_map.mp mem
    exact part_at i imem
  subst new_is
  simp only [ite_true] at hrest
  obtain ⟨still, u3, hpass, hrest⟩ := then_ok hrest
  have still_is : still = true := by
    have h := lifted_ok hpass
    rw [hv] at h
    exact passesNew_ok items _ part_at 0 _ (by omega) h
  subst still_is
  simp only [ite_true] at hrest
  obtain ⟨given, u4, hgives, hrest⟩ := then_ok hrest
  have : given = false := by cases hrest; rfl
  subst this
  have := right false (lifted_ok hgives)
  cases this
