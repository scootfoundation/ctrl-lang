import Model
set_option linter.unusedSimpArgs false
open Trellis
open Trellis.Steps

/-- `onlyThatNameIsHidden` gives `true` for every pair of names: each of the three
expressions is the one the claim says, and each check passes. -/
theorem onlyThatNameIsHidden_true (name found : Trellis.Text) :
    «claims».«onlyThatNameIsHidden» name found = some (.ok true) := by
  unfold «claims».«onlyThatNameIsHidden» «reuse».«notReturned» «claims».«at» «claims».«plainType»
    «claims».«isSum» «claims».«isCall» «claims».«isLocal» «claims».«none» Trellis.index Trellis.length
  by_cases h : found = name
  · subst h
    simp [pure_bind, bind_pure, bind_ok, pure_ok, Trellis.index, Trellis.length]
  · simp [h, pure_bind, bind_pure, bind_ok, pure_ok, Trellis.index, Trellis.length]

theorem Proof.«claims».«onlyThatNameIsHidden».holds : Claim.«claims».«onlyThatNameIsHidden».holds := by
  intro name found h
  rw [onlyThatNameIsHidden_true name found] at h
  cases h

/-! `otherExpressionsAreLeft`: a call of another function is left, and the read of the word is too. -/

theorem lifted_pure_E {σ ε α : Type} (a : α) : (liftM (pure a : M α) : E σ ε α) = pure a := by
  funext s; rfl

theorem other_ok (id called word : Trellis.Text) :
    «claims».«otherExpressionsAreLeft» id called word = some (.ok true) := by
  unfold «claims».«otherExpressionsAreLeft»
  by_cases hid : id = called
  · simp [hid]; rfl
  · have hcid : ¬ called = id := fun h => hid h.symm
    simp only [beq_iff_eq, hid, ite_false, if_false, Bool.false_eq_true]
    unfold «claims».«unchanged» «claims».«isLocal» «claims».«isBuild» «claims».«program»
    simp [hcid, lifted_pure_E, «reuse».«calling», «claims».«at», «claims».«plainType», «claims».«none», pure_bind, bind_pure, bind_ok, pure_ok, ok_bind, Trellis.run_eq, Trellis.handling_run, Trellis.pure_run, Except.mapError, exists_eq_left, exists_eq_right, Option.some.injEq, Except.ok.injEq, Trellis.index, Trellis.length, «claims».«isBuild»]
    done

theorem Proof.«claims».«otherExpressionsAreLeft».holds : Claim.«claims».«otherExpressionsAreLeft».holds := by
  intro id called word h
  rw [other_ok id called word] at h
  cases h
