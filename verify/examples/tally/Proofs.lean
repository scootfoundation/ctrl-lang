import Model

open Trellis

/-- The handler `tally` installs. -/
private def counter : «tally».«Count».Ops (Unit × (Int × Unit)) (Empty ⊕ Empty) :=
  { «one» := (fun _ => do { let v := (← Trellis.add (← Trellis.read (fun l => l.1)) (1 : Int)); Trellis.write (fun l => (v, l.2)); return () }) }

/-- What one call of the operation does to the count. -/
private theorem one_runs (n : Int) :
    counter.«one» () ((), (n, ())) =
      if smallest ≤ n + 1 ∧ n + 1 ≤ largest then some (.ok (), ((), (n + 1, ())))
      else some (.error (.stop .overflow), ((), (n, ()))) := by
  by_cases fits : smallest ≤ n + 1 ∧ n + 1 ≤ largest <;>
    simp [counter, bind_run, pure_run, read_run, write_run, lift_run, Trellis.add, checked, fits] <;> rfl

/-- Visiting adds the length of the list to the count, unless the count overflows. -/
private theorem visit_runs (items : List String) : ∀ n : Int,
    «tally».«visit» counter items ((), (n, ())) = some (.ok (), ((), (n + items.length, ()))) ∨
    ∃ m, «tally».«visit» counter items ((), (n, ())) = some (.error (.stop .overflow), ((), (m, ()))) := by
  induction items with
  | nil =>
    intro n
    left
    rw [«tally».«visit».eq_def]
    simp [pure_run]
  | cons first rest ih =>
    intro n
    rw [«tally».«visit».eq_def]
    simp only [bind_run, pure_run, one_runs]
    by_cases fits : smallest ≤ n + 1 ∧ n + 1 ≤ largest
    · rcases ih (n + 1) with h | ⟨m, h⟩
      · left
        have more : n + 1 + (rest.length : Int) = n + ((rest.length : Int) + 1) := by omega
        simp [fits, h, more]
      · right
        exact ⟨m, by simp [fits, h]⟩
    · right
      exact ⟨n, by simp [fits]⟩

theorem Proof.«claims».«countsEveryItem».holds : Claim.«claims».«countsEveryItem».holds := by
  intro items
  have tallied : «tally».«tally» items = some (.ok (items.length : Int)) ∨
      «tally».«tally» items = some (.error .overflow) := by
    have body : «tally».«tally» items = Trellis.run (Trellis.handling (σ := Unit) (ε := Empty)
        (L := Int × Unit) (A := Empty) ((0 : Int), ())
        (do let _ := (← «tally».«visit» counter items); return (← Trellis.read (fun l => l.1)))
        (fun x => nomatch x)) := by
      unfold «tally».«tally» counter
      rfl
    rw [body]
    simp only [run_eq, handling_run, bind_run]
    rcases visit_runs items 0 with h | ⟨m, h⟩
    · left
      simp [h, read_run]
      rfl
    · right
      simp [h]
      rfl
  have claim : «claims».«countsEveryItem» items =
      («tally».«tally» items >>= fun n => pure (n == Trellis.length items)) := rfl
  rw [claim]
  rcases tallied with h | h <;> rw [h]
  · show some (Except.ok ((items.length : Int) == Trellis.length items)) ≠ _
    simp [Trellis.length]
  · show some (Except.error Stop.overflow) ≠ _
    simp
