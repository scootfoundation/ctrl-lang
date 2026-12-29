import Model
set_option linter.unusedSimpArgs false
open Trellis

/-! What the list functions a claim uses give, when their functions only look. -/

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

/-! Names in order. -/

theorem less_trans (a b c : Trellis.Text) (one : a < b) (two : b < c) : a < c :=
  List.lt_trans one two

theorem less_irrefl (a : Trellis.Text) : ¬ a < a := List.lt_irrefl a

theorem less_total (a b : Trellis.Text) (differ : a ≠ b) (no : ¬ a < b) : b < a := by
  rcases List.le_iff_lt_or_eq.mp (List.not_lt.mp no) with h | h
  · exact h
  · exact absurd h.symm differ

abbrev Entries := List (Trellis.Text × Bool)

def Sorted (es : Entries) : Prop := (es.map Prod.fst).Pairwise (· < ·)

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
    · rw [if_neg same, if_neg before, List.map_cons, List.mem_cons, ih, List.map_cons, List.mem_cons]
      exact or_left_comm

theorem place_sorted (key : Trellis.Text) (value : Bool) (es : Entries) (sorted : Sorted es) :
    Sorted (Trellis.Map.place key value es) := by
  induction es with
  | nil => simp [Sorted, Trellis.Map.place]
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    unfold Sorted at sorted ih ⊢
    rw [List.map_cons, List.pairwise_cons] at sorted
    obtain ⟨first, others⟩ := sorted
    unfold Trellis.Map.place
    by_cases same : key = k
    · subst same
      rw [if_pos rfl, List.map_cons, List.pairwise_cons]
      exact ⟨first, others⟩
    by_cases before : key < k
    · rw [if_neg same, if_pos before, List.map_cons, List.pairwise_cons, List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, first, others⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact before
      · exact less_trans _ _ _ before (first x hx)
    · rw [if_neg same, if_neg before, List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih others⟩
      rcases (place_mem key value rest x).mp hx with rfl | hx
      · exact less_total _ _ same before
      · exact first x hx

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

theorem names_sorted (list : List Trellis.Text) (start : Trellis.Map Trellis.Text Bool)
    (sorted : Sorted start.entries) : Sorted (names list start).entries := by
  induction list generalizing start with
  | nil => exact sorted
  | cons n rest ih => exact ih (start.set n true) (place_sorted _ _ _ sorted)

abbrev sorted (list : List Trellis.Text) : List Trellis.Text := (names list Trellis.Map.empty).keys

theorem sorted_is (list : List Trellis.Text) : «util».«sortedNames» list = pure (sorted list) := by
  unfold «util».«sortedNames» Trellis.fold
  simp only [bind_pure_comp, List.foldlM_pure, map_pure]
  rfl

theorem sorted_mem (list : List Trellis.Text) (x : Trellis.Text) : x ∈ sorted list ↔ x ∈ list := by
  rw [names_mem]
  simp [Trellis.Map.keys, Trellis.Map.empty]

theorem sorted_order (list : List Trellis.Text) : (sorted list).Pairwise (· < ·) :=
  names_sorted list Trellis.Map.empty List.Pairwise.nil

theorem same_members (a b : List Trellis.Text) (one : a.Pairwise (· < ·)) (two : b.Pairwise (· < ·))
    (same : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y _ => exact absurd ((same y).mpr List.mem_cons_self) List.not_mem_nil
  | cons x rest ih =>
    cases b with
    | nil => exact absurd ((same x).mp List.mem_cons_self) List.not_mem_nil
    | cons y other =>
      rw [List.pairwise_cons] at one two
      have heads : x = y := by
        rcases List.mem_cons.mp ((same x).mp List.mem_cons_self) with h | h
        · exact h
        rcases List.mem_cons.mp ((same y).mpr List.mem_cons_self) with k | k
        · exact k.symm
        exact absurd (less_trans _ _ _ (one.1 y k) (two.1 x h)) (less_irrefl x)
      subst heads
      rw [ih other one.2 two.2 (fun z => ?_)]
      constructor
      · intro hz
        rcases List.mem_cons.mp ((same z).mp (List.mem_cons_of_mem _ hz)) with h | h
        · exact absurd (one.1 z hz) (h ▸ less_irrefl x)
        · exact h
      · intro hz
        rcases List.mem_cons.mp ((same z).mpr (List.mem_cons_of_mem _ hz)) with h | h
        · exact absurd (two.1 z hz) (h ▸ less_irrefl x)
        · exact h

/-! Looking along a list. -/

theorem index_get {α : Type} (list : List α) (at' : Int) (v : α) (h : Trellis.index list at' = some (.ok v)) :
    0 ≤ at' ∧ list[at'.toNat]? = some v := by
  unfold Trellis.index at h
  split at h
  · exact absurd h nofun
  · split at h
    · cases h; exact ⟨by omega, ‹_›⟩
    · exact absurd h nofun

/-- `before` says whether the name is at an earlier place. -/
theorem before_is (list : List Trellis.Text) (name : Trellis.Text) (at' : Int) (b : Bool)
    (h : «claims».«before» list name at' = some (.ok b)) :
    b = true ↔ ∃ i : Nat, (i : Int) < at' ∧ list[i]? = some name := by
  induction n : at'.toNat generalizing at' with
  | zero =>
    rw [«claims».«before».eq_def] at h
    have low : at' ≤ 0 := by omega
    simp only [low, decide_true, if_true, bind_pure, pure_ok] at h
    subst h
    refine ⟨nofun, fun ⟨i, small, _⟩ => by omega⟩
  | succ k ih =>
    rw [«claims».«before».eq_def] at h
    have high : ¬ at' ≤ 0 := by omega
    simp only [high, decide_false, Bool.false_eq_true, if_false, bind_pure, bind_ok] at h
    obtain ⟨m, hm, v, hv, h⟩ := h
    have less : m = at' - 1 := (((checked_eq_ok _ _).mp hm).2.symm)
    subst less
    have got := (index_get _ _ _ hv).2
    by_cases same : v = name
    · subst same
      simp only [beq_self_eq_true, if_true, pure_ok] at h
      subst h
      exact ⟨fun _ => ⟨(at' - 1).toNat, by omega, got⟩, fun _ => rfl⟩
    · have no : (v == name) = false := by simpa using same
      simp only [no, Bool.false_eq_true, if_false, bind_pure, bind_ok] at h
      obtain ⟨next, hnext, h⟩ := h
      have := (((checked_eq_ok _ _).mp hnext).2.symm)
      subst this
      rw [ih (at' - 1) h (by omega)]
      constructor
      · rintro ⟨i, small, there⟩
        exact ⟨i, by omega, there⟩
      · rintro ⟨i, small, there⟩
        refine ⟨i, ?_, there⟩
        have : i ≠ (at' - 1).toNat := by
          intro e
          rw [e, got] at there
          exact same (Option.some.inj there)
        omega

/-! The claims. -/

theorem same_of (a b : Bool) (h : (pure (a == b) : M Bool) = some (.ok false)) (same : a = b) : False := by
  rw [pure_ok] at h
  subst same
  simp at h

theorem contains_sorted (list : List Text) (x : Text) : (sorted list).contains x = list.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, sorted_mem]

theorem Proof.«claims».«unionHasBoth».holds : Claim.«claims».«unionHasBoth».holds := by
  intro first second name h
  unfold «claims».«unionHasBoth» «util».«union» at h
  simp only [sorted_is, pure_bind, bind_pure] at h
  have union : (sorted (first ++ second)).contains name = (first.contains name || second.contains name) := by
    rw [contains_sorted, List.contains_append]
  rw [union] at h
  by_cases one : name ∈ first <;> by_cases two : name ∈ second <;> simp [one, two, pure_ok] at h

theorem Proof.«claims».«withoutDrops».holds : Claim.«claims».«withoutDrops».holds := by
  intro first second name h
  unfold «claims».«withoutDrops» «util».«without» at h
  simp only [filter_pure, pure_bind, bind_pure] at h
  have kept : (first.filter (fun x => !second.contains x)).contains name =
      (first.contains name && !second.contains name) := by
    rw [Bool.eq_iff_iff]
    simp [List.contains_iff_mem]
  rw [kept] at h
  by_cases one : name ∈ first <;> by_cases two : name ∈ second <;> simp [one, two, pure_ok] at h

theorem Proof.«claims».«bothKeeps».holds : Claim.«claims».«bothKeeps».holds := by
  intro first second name h
  unfold «claims».«bothKeeps» «util».«both» at h
  simp only [filter_pure, pure_bind, bind_pure] at h
  have kept : (first.filter (fun x => second.contains x)).contains name =
      (first.contains name && second.contains name) := by
    rw [Bool.eq_iff_iff]
    simp [List.contains_iff_mem]
  rw [kept] at h
  by_cases one : name ∈ first <;> by_cases two : name ∈ second <;> simp [one, two, pure_ok] at h

theorem Proof.«claims».«withinMeansAll».holds : Claim.«claims».«withinMeansAll».holds := by
  intro names others name h
  unfold «claims».«withinMeansAll» «util».«within» at h
  simp only [all_pure, pure_bind, bind_pure] at h
  cases given : names.all (fun n => others.contains n) with
  | false => simp [given, pure_ok] at h
  | true =>
    cases here : names.contains name with
    | false => simp at here; simp [given, here, pure_ok] at h
    | true =>
      have there := List.all_eq_true.mp given name (List.contains_iff_mem.mp here)
      rw [given] at h
      simp only [here, there, Bool.not_true, Bool.false_eq_true, if_false, pure_bind, pure_ok] at h
      cases h

theorem Proof.«claims».«sortedKeepsNames».holds : Claim.«claims».«sortedKeepsNames».holds := by
  intro list name h
  unfold «claims».«sortedKeepsNames» at h
  simp only [sorted_is, pure_bind] at h
  exact same_of _ _ h (contains_sorted _ _)

theorem Proof.«claims».«sortedHasNoRepeats».holds : Claim.«claims».«sortedHasNoRepeats».holds := by
  intro list at' h
  unfold «claims».«sortedHasNoRepeats» at h
  simp only [sorted_is, pure_bind] at h
  by_cases low : at' < 0
  · simp [low, pure_ok] at h
  by_cases high : at' ≥ Trellis.length (sorted list)
  · simp [low, high, pure_ok] at h
  simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_ok, pure_ok] at h
  obtain ⟨name, hn, b, hb, h⟩ := h
  have got := (index_get _ _ _ hn).2
  cases b with
  | false => cases h
  | true =>
    obtain ⟨i, small, there⟩ := (before_is _ _ _ _ hb).mp rfl
    obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp there
    obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.mp got
    have := List.pairwise_iff_getElem.mp (sorted_order list) i at'.toNat hi hj (by omega)
    rw [ei, ej] at this
    exact less_irrefl _ this

/-- Alike lists are never found different. -/
theorem alike_self (list : List Text) (at' : Int) (low : 0 ≤ at') (b : Bool)
    (h : «claims».«alike» list list at' = some (.ok b)) : b = true := by
  induction n : list.length - at'.toNat generalizing at' with
  | zero =>
    rw [«claims».«alike».eq_def] at h
    have high : at' ≥ Trellis.length list := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, pure_ok] at h
    exact h
  | succ k ih =>
    rw [«claims».«alike».eq_def] at h
    have high : ¬ at' ≥ Trellis.length list := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false, high, decide_false, pure_bind, bind_pure,
      bind_ok] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    rw [hx] at hy
    cases hy
    simp only [beq_self_eq_true, if_true, bind_ok] at h
    obtain ⟨next, hn, h⟩ := h
    have := (((checked_eq_ok _ _).mp hn).2.symm)
    subst this
    exact ih (at' + 1) (by omega) h (by omega)

theorem Proof.«claims».«sameNamesSameSet».holds : Claim.«claims».«sameNamesSameSet».holds := by
  intro first second h
  unfold «claims».«sameNamesSameSet» «util».«within» at h
  simp only [all_pure, sorted_is, pure_bind] at h
  cases one : first.all (fun n => second.contains n) with
  | false => simp [one, pure_ok] at h
  | true =>
  cases two : second.all (fun n => first.contains n) with
  | false => simp [one, two, pure_ok] at h
  | true =>
  simp only [one, two, Bool.not_true, Bool.false_eq_true, if_false, pure_bind, bind_pure] at h
  have same : sorted first = sorted second := by
    refine same_members _ _ (sorted_order _) (sorted_order _) (fun x => ?_)
    rw [sorted_mem, sorted_mem]
    exact ⟨fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp one x hx),
      fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp two x hx)⟩
  rw [same] at h
  exact Bool.noConfusion (alike_self _ 0 (by omega) _ h)

/-- `indexOf` finds the first from where it starts. -/
theorem indexFrom_is (list : List Text) (name : Text) (at' r : Int) (low : 0 ≤ at')
    (h : «util».«indexFrom» list name at' = some (.ok r))
    (none_ : ∀ i : Nat, (i : Int) < at' → list[i]? ≠ some name) :
    (name ∉ list ∧ r = -1) ∨
      (0 ≤ r ∧ list[r.toNat]? = some name ∧ ∀ i : Nat, (i : Int) < r → list[i]? ≠ some name) := by
  induction n : list.length - at'.toNat generalizing at' with
  | zero =>
    rw [«util».«indexFrom».eq_def] at h
    have high : at' ≥ Trellis.length list := by unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, pure_ok] at h
    refine .inl ⟨fun m => ?_, h.symm⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem m
    have := (List.getElem?_eq_some_iff.mp hi).1
    unfold Trellis.length at high
    simp only [Int.ofNat_eq_natCast] at high
    exact none_ i (by omega) hi
  | succ k ih =>
    rw [«util».«indexFrom».eq_def] at h
    have high : ¬ at' ≥ Trellis.length list := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_ok] at h
    obtain ⟨x, hx, h⟩ := h
    have got := (index_get _ _ _ hx).2
    by_cases same : x = name
    · subst same
      simp only [beq_self_eq_true, if_true, pure_ok] at h
      subst h
      exact .inr ⟨low, got, none_⟩
    · have no : (x == name) = false := by simpa using same
      simp only [no, Bool.false_eq_true, if_false, pure_bind, bind_ok] at h
      obtain ⟨next, hn, h⟩ := h
      have := (((checked_eq_ok _ _).mp hn).2.symm)
      subst this
      refine ih (at' + 1) (by omega) (by simpa [bind_pure] using h) (fun i small => ?_) (by omega)
      by_cases e : i = at'.toNat
      · rw [e, got]
        exact fun c => same (Option.some.inj c)
      · exact none_ i (by omega)

theorem Proof.«claims».«indexOfFinds».holds : Claim.«claims».«indexOfFinds».holds := by
  intro list name h
  unfold «claims».«indexOfFinds» «util».«indexOf» at h
  simp only [bind_pure, pure_bind, bind_ok] at h
  obtain ⟨r, hr, h⟩ := h
  have found := indexFrom_is list name 0 r (by omega) hr (fun i small => by omega)
  cases here : list.contains name with
  | false =>
    have absent : name ∉ list := fun m => by
      rw [List.contains_iff_mem.mpr m] at here
      cases here
    rcases found with ⟨_, rfl⟩ | ⟨_, there, _⟩
    · simp [here, absent, pure_ok] at h
    · exact absent (List.mem_of_getElem? there)
  | true =>
    rcases found with ⟨absent, _⟩ | ⟨low, there, first_⟩
    · exact absent (List.contains_iff_mem.mp here)
    have small := (List.getElem?_eq_some_iff.mp there).1
    have inside : r < Trellis.length list := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have get : Trellis.index list r = pure name := by
      unfold Trellis.index
      rw [if_neg (by omega), there]
    simp only [here, Bool.not_true, Bool.false_eq_true, if_false, pure_bind, ge_iff_le, low, decide_true,
      if_true, inside, get, beq_self_eq_true, bind_pure, bind_ok] at h
    obtain ⟨b, hb, h⟩ := h
    cases b with
    | false => simp [pure_ok] at h
    | true =>
      obtain ⟨i, less, at_⟩ := (before_is _ _ _ _ hb).mp rfl
      exact first_ i less at_
