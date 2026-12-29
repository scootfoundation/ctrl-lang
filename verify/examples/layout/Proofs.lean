import Model
set_option linter.unusedSimpArgs false
open Trellis

abbrev Layout := «layout».«Layout»

/-! What the functions compute, as plain Lean. -/

def held : Layout → List Bool
  | .«Word» => [false]
  | .«Single» => [false]
  | .«Pointed» => [true]
  | .«Inline» words => words

theorem held_is (found : Layout) : «layout».«wordsIn» found = pure (held found) := by
  cases found <;> simp [«layout».«wordsIn», held]

def single : Layout → Bool
  | .«Single» => true
  | _ => false

/-- The words of a record: two `single`s next to each other share one. -/
def wordsOf : List Layout → List Bool
  | [] => []
  | [a] => held a
  | a :: b :: rest => if single a && single b then false :: wordsOf rest else held a ++ wordsOf (b :: rest)

/-- The word a field starts in. -/
def startOf : List Layout → Nat → Nat
  | [], _ => 0
  | [a], n => if n = 0 then 0 else (held a).length
  | a :: b :: rest, n =>
    if single a && single b then (if n < 2 then 0 else 1 + startOf rest (n - 2))
    else (if n = 0 then 0 else (held a).length + startOf (b :: rest) (n - 1))

theorem single_is (found : Layout) : «layout».«isSingle» found = pure (single found) := by
  cases found <;> simp [«layout».«isSingle», single]

theorem pair_one (a : Layout) : «layout».«pairFirst» [a] = pure false := by
  cases a <;> simp [«layout».«pairFirst», «layout».«startsSingle», «layout».«isSingle»]

theorem pair_two (a b : Layout) (rest : List Layout) :
    «layout».«pairFirst» (a :: b :: rest) = pure (single a && single b) := by
  cases a <;> cases b <;> simp [«layout».«pairFirst», «layout».«startsSingle», «layout».«isSingle», single]

theorem all_is (fields : List Layout) : «layout».«allWords» fields = pure (wordsOf fields) := by
  induction fields using wordsOf.induct with
  | case1 => rw [«layout».«allWords».eq_def]; simp [wordsOf]
  | case2 a =>
    rw [«layout».«allWords».eq_def]
    have none : «layout».«allWords» [] = pure [] := by rw [«layout».«allWords».eq_def]
    simp [pair_one, held_is, none, wordsOf]
  | case3 a b rest both ih =>
    rw [«layout».«allWords».eq_def]
    simp [pair_two, both, «layout».«after», ih, wordsOf]
  | case4 a b rest both ih =>
    rw [«layout».«allWords».eq_def]
    simp [pair_two, both, held_is, ih, wordsOf]

theorem index_get {α : Type} (list : List α) (at' : Int) (v : α) (h : Trellis.index list at' = some (.ok v)) :
    0 ≤ at' ∧ list[at'.toNat]? = some v := by
  unfold Trellis.index at h
  split at h
  · exact absurd h nofun
  · split at h
    · cases h; exact ⟨by omega, ‹_›⟩
    · exact absurd h nofun

/-- Where a field starts: what `startOf` says. -/
theorem offset_is (fields : List Layout) (at' r : Int) (low : 0 ≤ at')
    (h : «layout».«offsetOf» fields at' = some (.ok r)) : r = startOf fields at'.toNat := by
  induction fields using wordsOf.induct generalizing at' r with
  | case1 =>
    rw [«layout».«offsetOf».eq_def] at h
    simp [pure_ok] at h
    simp [startOf, ← h]
  | case2 a =>
    rw [«layout».«offsetOf».eq_def] at h
    simp only [pair_one, pure_bind, Bool.false_eq_true, if_false, bind_pure] at h
    by_cases first : at' = 0
    · subst first
      simp [pure_ok] at h
      simp [startOf, ← h]
    have no : (at' == 0) = false := by simpa using first
    simp only [no, Bool.false_eq_true, if_false, bind_pure, bind_ok] at h
    obtain ⟨size, hs, two, h2, before, hb, h⟩ := h
    have e2 := ((checked_eq_ok _ _).mp h2).2.symm
    have sum := ((checked_eq_ok _ _).mp h).2.symm
    rw [«layout».«offsetOf».eq_def] at hb
    simp [pure_ok] at hb
    unfold «layout».«size» at hs
    rw [held_is, pure_bind, pure_ok] at hs
    have other : at'.toNat ≠ 0 := by omega
    simp [startOf, other, sum, ← hb, ← hs, Trellis.length]
  | case3 a b rest both ih =>
    rw [«layout».«offsetOf».eq_def] at h
    simp only [pair_two, both, pure_bind, if_true, bind_pure] at h
    by_cases early : at' < 2
    · simp [early, pure_ok] at h
      have : at'.toNat < 2 := by omega
      simp [startOf, both, this, ← h]
    simp only [early, decide_false, Bool.false_eq_true, if_false, bind_pure, «layout».«after», pure_bind,
      bind_ok] at h
    obtain ⟨two, h2, before, hb, h⟩ := h
    have e2 := ((checked_eq_ok _ _).mp h2).2.symm
    have sum := ((checked_eq_ok _ _).mp h).2.symm
    subst e2
    have before_is := ih (at' - 2) before (by omega) hb
    have late : ¬ at'.toNat < 2 := by omega
    have place : (at' - 2).toNat = at'.toNat - 2 := by omega
    rw [place] at before_is
    simp [startOf, both, late, sum, before_is]
  | case4 a b rest both ih =>
    rw [«layout».«offsetOf».eq_def] at h
    simp only [pair_two, both, pure_bind, Bool.false_eq_true, if_false, bind_pure] at h
    by_cases first : at' = 0
    · subst first
      simp [pure_ok] at h
      simp [startOf, both, ← h]
    have no : (at' == 0) = false := by simpa using first
    simp only [no, Bool.false_eq_true, if_false, bind_pure, bind_ok] at h
    obtain ⟨size, hs, two, h2, before, hb, h⟩ := h
    have e2 := ((checked_eq_ok _ _).mp h2).2.symm
    have sum := ((checked_eq_ok _ _).mp h).2.symm
    subst e2
    have before_is := ih (at' - 1) before (by omega) hb
    unfold «layout».«size» at hs
    rw [held_is, pure_bind, pure_ok] at hs
    have other : at'.toNat ≠ 0 := by omega
    have place : (at' - 1).toNat = at'.toNat - 1 := by omega
    rw [place] at before_is
    simp [startOf, both, other, sum, before_is, ← hs, Trellis.length]

/-- The words of field `at` are those of the record from where it starts. -/
theorem word_at (fields : List Layout) (at' word : Nat) (field : Layout) (got : fields[at']? = some field)
    (inside : word < (held field).length) :
    (wordsOf fields)[startOf fields at' + word]? = (held field)[word]? := by
  induction fields using wordsOf.induct generalizing at' with
  | case1 => simp at got
  | case2 a =>
    cases at' with
    | zero => simp at got; subst got; simp [wordsOf, startOf]
    | succ n => simp at got
  | case3 a b rest both ih =>
    have lone : ∀ x : Layout, single x = true → held x = [false] := by
      intro x h; cases x <;> simp [single, held] at h ⊢
    have pair := Bool.and_eq_true_iff.mp both
    match at', got with
    | 0, got =>
      simp at got; subst got
      rw [lone _ pair.1] at inside ⊢
      have : word = 0 := by simpa using inside
      simp [wordsOf, startOf, both, this]
    | 1, got =>
      simp at got; subst got
      rw [lone _ pair.2] at inside ⊢
      have : word = 0 := by simpa using inside
      simp [wordsOf, startOf, both, this]
    | n + 2, got =>
      simp at got
      have again := ih n got
      have late : ¬ n + 2 < 2 := by omega
      simp only [wordsOf, startOf, both, if_true, late, if_false, Nat.add_sub_cancel]
      rw [show 1 + startOf rest n + word = (startOf rest n + word) + 1 by omega, List.getElem?_cons_succ]
      exact again
  | case4 a b rest both ih =>
    cases at' with
    | zero =>
      simp at got; subst got
      simp [wordsOf, startOf, both, List.getElem?_append_left inside]
    | succ n =>
      rw [List.getElem?_cons_succ] at got
      have again := ih n got
      have other : n + 1 ≠ 0 := by omega
      simp only [wordsOf, startOf, both, Bool.false_eq_true, if_false, other, Nat.add_sub_cancel]
      rw [List.getElem?_append_right (by omega),
        show (held a).length + startOf (b :: rest) n + word - (held a).length = startOf (b :: rest) n + word by omega]
      exact again

theorem Proof.«claims».«wordsWhereOffsetSays».holds : Claim.«claims».«wordsWhereOffsetSays».holds := by
  intro fields at' word h
  unfold «claims».«wordsWhereOffsetSays» at h
  by_cases outside : at' < 0 ∨ at' ≥ Trellis.length fields
  · rcases outside with o | o <;> simp [o, pure_ok] at h
  rw [not_or] at outside
  obtain ⟨low, high⟩ := outside
  simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind] at h
  by_cases below : word < 0
  · simp [below, pure_ok] at h
  unfold «layout».«size» at h
  simp only [below, decide_false, Bool.false_eq_true, if_false, held_is, all_is, pure_bind, bind_pure, bind_ok] at h
  obtain ⟨field, hf, h⟩ := h
  have got := (index_get _ _ _ hf).2
  by_cases past : word ≥ Trellis.length (held field)
  · simp [past, pure_ok] at h
  simp only [past, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_ok] at h
  obtain ⟨start, hs, h⟩ := h
  have start_is := offset_is _ _ _ (by omega) hs
  have inside : word.toNat < (held field).length := by
    unfold Trellis.length at past; simp only [Int.ofNat_eq_natCast] at past; omega
  have there := word_at _ _ _ _ got inside
  have whole : startOf fields at'.toNat + word.toNat < (wordsOf fields).length := by
    refine (List.getElem?_eq_some_iff.mp (there.trans (List.getElem?_eq_getElem inside))).1
  have low' : start ≥ 0 := by omega
  have fits : start + word < Trellis.length (wordsOf fields) := by
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
  have nat : (start + word).toNat = startOf fields at'.toNat + word.toNat := by omega
  have one : Trellis.index (wordsOf fields) (start + word) = pure ((held field)[word.toNat]'inside) := by
    unfold Trellis.index
    rw [if_neg (by omega), nat, there, List.getElem?_eq_getElem inside]
  have two : Trellis.index (held field) word = pure ((held field)[word.toNat]'inside) := by
    unfold Trellis.index
    rw [if_neg below, List.getElem?_eq_getElem inside]
  have field_is : Trellis.index fields at' = pure field := by
    unfold Trellis.index
    rw [if_neg low, got]
  simp only [low', decide_true, if_true, bind_ok] at h
  obtain ⟨total, added, h⟩ := h
  have total_is := ((checked_eq_ok _ _).mp added).2.symm
  subst total_is
  rw [decide_eq_true fits, if_pos rfl] at h
  have is : Trellis.add start word = pure (start + word) := added
  simp [is, one, two, field_is, held_is, pure_ok] at h

/-- What `recordOf` can give. -/
theorem record_is (fields : List Layout) (words : List Bool)
    (h : «layout».«recordOf» fields = some (.ok (.«Inline» words))) :
    (∃ placed_, «layout».«placed» fields = some (.ok placed_) ∧ words = wordsOf placed_) ∧
      0 < Trellis.length words ∧ Trellis.length words ≤ 16 := by
  unfold «layout».«recordOf» «layout».«widest» at h
  simp only [bind_pure, pure_bind, bind_ok] at h
  obtain ⟨placed_, hp, h⟩ := h
  obtain ⟨all, ha, h⟩ := h
  rw [all_is, pure_ok] at ha
  cases ha
  by_cases none_ : Trellis.length (wordsOf placed_) = 0
  · simp [none_, pure_ok] at h
  have no : (Trellis.length (wordsOf placed_) == 0) = false := by simpa using none_
  by_cases wide : Trellis.length (wordsOf placed_) > 16
  · simp [no, wide, pure_ok] at h
  simp [no, wide, pure_ok] at h
  subst h
  refine ⟨⟨placed_, hp, rfl⟩, ?_, by omega⟩
  unfold Trellis.length at none_ ⊢
  simp only [Int.ofNat_eq_natCast] at none_ ⊢
  omega

theorem Proof.«claims».«recordHoldsItsWords».holds : Claim.«claims».«recordHoldsItsWords».holds := by
  intro fields h
  unfold «claims».«recordHoldsItsWords» at h
  simp only [bind_pure, bind_ok] at h
  obtain ⟨found, hf, h⟩ := h
  cases found with
  | «Word» => simp [pure_ok] at h
  | «Single» => simp [pure_ok] at h
  | «Pointed» => simp [pure_ok] at h
  | «Inline» words =>
    obtain ⟨⟨placed_, hp, rfl⟩, _, _⟩ := record_is _ _ hf
    dsimp only at h
    rw [hp, ok_bind, all_is, pure_bind, pure_ok] at h
    simp at h

theorem Proof.«claims».«recordStaysSmall».holds : Claim.«claims».«recordStaysSmall».holds := by
  intro fields h
  unfold «claims».«recordStaysSmall» «layout».«widest» at h
  simp only [bind_pure, bind_ok] at h
  obtain ⟨found, hf, h⟩ := h
  cases found with
  | «Word» => simp [pure_ok] at h
  | «Single» => simp [pure_ok] at h
  | «Pointed» => simp [pure_ok] at h
  | «Inline» words =>
    obtain ⟨_, more, less⟩ := record_is _ _ hf
    simp [more, less, pure_ok] at h
