import Model
set_option linter.unusedSimpArgs false
open Trellis
open Trellis.Steps

/-! `copyLeavesOtherCalls` only needs `redirect` to give nothing for a call of a
function value that is not the parameter. The proof unfolds `redirect` once, and
goes through the strings list (which may stop, as on overflow) and the handler. -/

theorem none_bind_M {X Y : Type} (f : X → M Y) : Bind.bind (m := M) (none : M X) f = (none : M Y) := rfl
theorem err_bind_M {X Y : Type} (e : Stop) (f : X → M Y) :
    Bind.bind (m := M) (some (.error e) : M X) f = (some (.error e) : M Y) := rfl
theorem map_ok_M {X Y : Type} (f : X → Y) (x : X) :
    (f <$> (some (.ok x) : M X) : M Y) = (some (.ok (f x)) : M Y) := by
  simp [Functor.map, Option.map, Except.map]; rfl
theorem lifted_pure {σ ε α : Type} (a : α) : (liftM (pure a : M α) : E σ ε α) = pure a := by
  funext s; rfl

theorem copyLeaves_holds (name given callee : Trellis.Text) (words : List Trellis.Text) :
    «claims».«copyLeavesOtherCalls» name given callee words ≠ some (.ok false) := by
  intro h
  unfold «claims».«copyLeavesOtherCalls» at h
  unfold «claims».«at» «claims».«none» «claims».«redirected» «claims».«emptyProgram» at h
  simp only [pure_bind, bind_pure, bind_ok, pure_ok, ok_bind] at h
  unfold «specialize».«redirect» at h
  cases hs : «claims».«strings» words 0 with
  | none =>
    simp [hs, none_bind_M, «claims».«plainType», pure_bind] at h
    all_goals (try split at h)
    all_goals (try split at h)
    all_goals (first | cases h | simp [pure_ok] at h)
  | some r =>
    cases r with
    | error e =>
      simp [hs, err_bind_M, «claims».«plainType», pure_bind] at h
      all_goals (try split at h)
      all_goals (try split at h)
      all_goals (first | cases h | simp [pure_ok] at h)
    | ok l =>
      by_cases hn : name = Trellis.text ""
      · simp [hs, hn, «specialize».«localName», «claims».«plainType», «claims».«emptyWorld», map_ok_M, pure_bind, bind_pure, bind_ok, pure_ok, ok_bind, Trellis.run_eq, Trellis.handling_run, Trellis.pure_run, Except.mapError, exists_eq_left, Option.some.injEq, Except.ok.injEq] at h
        all_goals (first | cases h | simp at h)
      · by_cases hc : callee = name
        · simp [hs, hc, hn, pure_ok] at h
        · simp [hs, hc, hn, «specialize».«localName», «claims».«plainType», «claims».«emptyWorld», lifted_pure, map_ok_M, pure_bind, bind_pure, bind_ok, pure_ok, ok_bind, Trellis.run_eq, Trellis.handling_run, Trellis.pure_run, Except.mapError, exists_eq_left, Option.some.injEq, Except.ok.injEq] at h

theorem Proof.«claims».«copyLeavesOtherCalls».holds : Claim.«claims».«copyLeavesOtherCalls».holds := by
  intro name given callee words
  exact copyLeaves_holds name given callee words
