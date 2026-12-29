import Model

open Trellis
open Trellis.Steps

/-- Whatever `without` gives from index `n` on is the items from `n` on, less one
when the index taken out is among them. It never gives a list of the wrong length. -/
private theorem without_length (items : List Text) (k : Int) : ∀ n : Nat, ∀ L,
    «specialize».«without» items k (n : Int) = some (.ok L) →
      (L.length : Int) + (if (n : Int) ≤ k ∧ k < (items.length : Int) then 1 else 0)
        = ((items.length - n : Nat) : Int) := by
  intro n
  refine Steps.upto (P := fun n => ∀ L,
      «specialize».«without» items k (n : Int) = some (.ok L) →
      (L.length : Int) + (if (n : Int) ≤ k ∧ k < (items.length : Int) then 1 else 0)
        = ((items.length - n : Nat) : Int)) items.length ?past ?step n
  case past =>
    intro n hn L h
    rw [«specialize».«without».eq_def] at h
    have ge := (at_end items n hn).2
    simp only [ge, decide_true, ite_true, pure_bind, pure_ok] at h
    subst h
    have : ¬ ((n : Int) ≤ k ∧ k < (items.length : Int)) := by omega
    simp only [this, ite_false]
    have : items.length - n = 0 := by omega
    simp [this]
  case step =>
    intro n hn ih L h
    have inside := (Steps.inside items n hn).2
    rw [«specialize».«without».eq_def] at h
    simp only [inside, decide_false, Bool.false_eq_true, ite_false, bind_pure] at h
    by_cases hk : (n : Int) = k
    · have hb : ((n : Int) == k) = true := by simp [hk]
      simp only [hb, ite_true] at h
      obtain ⟨a, ha, hw⟩ := (bind_ok _ _ _).mp h
      obtain rfl : a = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ ha; omega
      have := ih L hw
      subst hk
      split at this <;> split <;> omega
    · have hb : ((n : Int) == k) = false := by simp [hk]
      simp only [hb, Bool.false_eq_true, ite_false] at h
      obtain ⟨x, _, h1⟩ := (bind_ok _ _ _).mp h
      obtain ⟨a, ha, h2⟩ := (bind_ok _ _ _).mp h1
      obtain ⟨r, hr, h3⟩ := (bind_ok _ _ _).mp h2
      rw [pure_ok] at h3
      obtain rfl : a = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ ha; omega
      have := ih r hr
      subst h3
      simp only [List.cons_append, List.nil_append, List.length_cons]
      push_cast
      split at this <;> split <;> omega

/-- A `throw` gives no value. -/
private theorem throw_ne {α : Type} (e : Stop) (b : α) : (throw e : M α) ≠ some (.ok b) :=
  fun h => by
    have h' : some (Except.error e) = some (Except.ok b) := h
    cases h'

theorem Proof.«claims».«droppedLength».holds : Claim.«claims».«droppedLength».holds := by
  intro items k h
  unfold «claims».«droppedLength» at h
  obtain ⟨c, hc, h⟩ := (bind_ok _ _ _).mp h
  have len := without_length items k 0 c (by simpa using hc)
  simp only [Int.natCast_zero, Nat.sub_zero] at len
  by_cases p : 0 ≤ k ∧ k < (items.length : Int)
  · rw [if_pos p] at len
    have e : (c.length : Int) = items.length - 1 := by omega
    by_cases fit : -9223372036854775808 ≤ (items.length : Int) - 1 ∧ (items.length : Int) - 1 ≤ 9223372036854775807
    · simp [Trellis.length, Trellis.sub, checked, smallest, largest, p.1, p.2, fit, e] at h
      rw [pure_ok] at h; cases h
    · simp [Trellis.length, Trellis.sub, checked, smallest, largest, p.1, p.2, fit] at h
      exact throw_ne _ _ h
  · have e : (c.length : Int) = items.length := by
      have none : ¬ (0 ≤ k ∧ k < (items.length : Int)) := p
      simp only [none, ite_false, Int.add_zero] at len; omega
    by_cases fit : (items.length : Int) ≤ 9223372036854775807
    · by_cases p0 : 0 ≤ k <;> by_cases p1 : k < (items.length : Int) <;>
        simp [Trellis.length, Int.ofNat_eq_coe, Trellis.sub, checked, smallest, largest, p0, p1, fit, e] at h
      all_goals first
        | (rw [pure_ok] at h; cases h)
        | exact throw_ne _ _ h
        | exact absurd ⟨by assumption, by assumption⟩ p
    · by_cases p0 : 0 ≤ k <;> by_cases p1 : k < (items.length : Int) <;>
        simp [Trellis.length, Int.ofNat_eq_coe, Trellis.sub, checked, smallest, largest, p0, p1, fit] at h
      all_goals first
        | (rw [pure_ok] at h; cases h)
        | exact throw_ne _ _ h
        | exact absurd ⟨by assumption, by assumption⟩ p
