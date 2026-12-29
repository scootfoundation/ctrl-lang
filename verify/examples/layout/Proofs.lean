import Model
set_option linter.unusedSimpArgs false
open Trellis

abbrev Layout := «layout».«Layout»

/-! What the functions compute, as plain Lean. -/

def held : Layout → List Bool
  | .«Word» => [false]
  | .«Pointed» => [true]
  | .«Inline» words => words

theorem held_is (found : Layout) : «layout».«wordsIn» found = pure (held found) := by
  cases found <;> simp [«layout».«wordsIn», held]

theorem all_is (fields : List Layout) : «layout».«allWords» fields = pure (fields.flatMap held) := by
  unfold «layout».«allWords» Trellis.fold
  have : ∀ done : List Bool, List.foldlM (m := M) (fun done one => do pure (done ++ (← «layout».«wordsIn» one)))
      done fields = pure (done ++ fields.flatMap held) := by
    induction fields with
    | nil => intro done; simp
    | cons x rest ih =>
      intro done
      rw [List.foldlM_cons, held_is, pure_bind, pure_bind, ih, List.flatMap_cons, List.append_assoc]
  rw [this]
  simp

theorem index_get {α : Type} (list : List α) (at' : Int) (v : α) (h : Trellis.index list at' = some (.ok v)) :
    0 ≤ at' ∧ list[at'.toNat]? = some v := by
  unfold Trellis.index at h
  split at h
  · exact absurd h nofun
  · split at h
    · cases h; exact ⟨by omega, ‹_›⟩
    · exact absurd h nofun

/-- Where a field starts: after the words of those before it. -/
theorem offset_is (fields : List Layout) (at' r : Int) (low : 0 ≤ at')
    (h : «layout».«offsetOf» fields at' = some (.ok r)) :
    r = ((fields.take at'.toNat).flatMap held).length := by
  induction n : at'.toNat generalizing at' r with
  | zero =>
    have : at' = 0 := by omega
    subst this
    rw [«layout».«offsetOf».eq_def] at h
    simp [pure_ok] at h
    simp [← h]
  | succ k ih =>
    rw [«layout».«offsetOf».eq_def] at h
    have no : (at' == 0) = false := by
      have : at' ≠ 0 := by omega
      simpa using this
    simp only [no, Bool.false_eq_true, if_false, bind_pure, bind_ok] at h
    obtain ⟨one, h1, before, hb, two, h2, field, hf, size, hs, h⟩ := h
    have e1 := ((checked_eq_ok _ _).mp h1).2.symm
    have e2 := ((checked_eq_ok _ _).mp h2).2.symm
    have sum := ((checked_eq_ok _ _).mp h).2.symm
    subst e1 e2
    have before_is := ih (at' - 1) before (by omega) hb (by omega)
    have got := (index_get _ _ _ hf).2
    have place : (at' - 1).toNat = k := by omega
    rw [place] at got
    unfold «layout».«size» at hs
    rw [held_is, pure_bind, pure_ok] at hs
    rw [sum, before_is, ← hs, List.take_add_one, got]
    simp [Trellis.length]

/-- The words of field `at` follow those before it. -/
theorem word_at (fields : List Layout) (at' word : Nat) (field : Layout) (got : fields[at']? = some field)
    (inside : word < (held field).length) :
    (fields.flatMap held)[((fields.take at').flatMap held).length + word]? = (held field)[word]? := by
  obtain ⟨small, same⟩ := List.getElem?_eq_some_iff.mp got
  have split : fields = fields.take at' ++ field :: fields.drop (at' + 1) := by
    rw [← same, ← List.drop_eq_getElem_cons small, List.take_append_drop]
  conv => lhs; arg 1; rw [split]
  rw [List.flatMap_append, List.flatMap_cons, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left inside]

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
  have whole : ((fields.take at'.toNat).flatMap held).length + word.toNat < (fields.flatMap held).length := by
    refine (List.getElem?_eq_some_iff.mp (there.trans (List.getElem?_eq_getElem inside))).1
  have low' : start ≥ 0 := by omega
  have fits : start + word < Trellis.length (fields.flatMap held) := by
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
  have nat : (start + word).toNat = ((fields.take at'.toNat).flatMap held).length + word.toNat := by omega
  have one : Trellis.index (fields.flatMap held) (start + word) = pure ((held field)[word.toNat]'inside) := by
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
    (∃ placed_, «layout».«placed» fields = some (.ok placed_) ∧ words = placed_.flatMap held) ∧
      0 < Trellis.length words ∧ Trellis.length words ≤ 16 := by
  unfold «layout».«recordOf» «layout».«widest» at h
  simp only [bind_pure, pure_bind, bind_ok] at h
  obtain ⟨placed_, hp, h⟩ := h
  obtain ⟨all, ha, h⟩ := h
  rw [all_is, pure_ok] at ha
  cases ha
  by_cases none_ : Trellis.length (placed_.flatMap held) = 0
  · simp [none_, pure_ok] at h
  have no : (Trellis.length (placed_.flatMap held) == 0) = false := by simpa using none_
  by_cases wide : Trellis.length (placed_.flatMap held) > 16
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
  | «Pointed» => simp [pure_ok] at h
  | «Inline» words =>
    obtain ⟨_, more, less⟩ := record_is _ _ hf
    simp [more, less, pure_ok] at h
