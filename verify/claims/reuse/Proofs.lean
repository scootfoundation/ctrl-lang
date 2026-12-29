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
