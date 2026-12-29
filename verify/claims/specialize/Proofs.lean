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

/-! `removesThatItem`: what `without` gives, and that `movedDown` never gives false. -/

/-- The place taken out, counting from index `n`; past the end when nothing is. -/
def cutAt (items : List Text) (k : Int) (n : Nat) : Nat :=
  if (n : Int) ≤ k ∧ k < (items.length : Int) then (k - (n : Int)).toNat else items.length

theorem without_spec (items : List Text) (k : Int) : ∀ n : Nat, ∀ L,
    «specialize».«without» items k (n : Int) = some (.ok L) →
      L = (items.drop n).eraseIdx (cutAt items k n) := by
  intro n
  refine Steps.upto (P := fun n => ∀ L,
      «specialize».«without» items k (n : Int) = some (.ok L) →
      L = (items.drop n).eraseIdx (cutAt items k n)) items.length ?past ?step n
  case past =>
    intro n hn L h
    rw [«specialize».«without».eq_def] at h
    have ge := (at_end items n hn).2
    simp only [ge, decide_true, ite_true, pure_bind, pure_ok] at h
    subst h
    have : items.drop n = [] := List.drop_eq_nil_of_le hn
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
      have IH := ih L hw
      have c0 : cutAt items k n = 0 := by
        unfold cutAt
        rw [if_pos ⟨by omega, by omega⟩]
        omega
      have e3 : cutAt items k (n + 1) = items.length := by
        unfold cutAt; rw [if_neg (by omega)]
      rw [IH, c0, List.drop_eq_getElem_cons hn, List.eraseIdx_cons_zero, e3]
      exact List.eraseIdx_of_length_le (by simp only [List.length_drop]; omega)
    · have hb : ((n : Int) == k) = false := by simp [hk]
      simp only [hb, Bool.false_eq_true, ite_false] at h
      obtain ⟨x, hx, h1⟩ := (bind_ok _ _ _).mp h
      obtain ⟨a, ha, h2⟩ := (bind_ok _ _ _).mp h1
      obtain ⟨r, hr, h3⟩ := (bind_ok _ _ _).mp h2
      rw [pure_ok] at h3
      obtain rfl : a = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ ha; omega
      have IH := ih r hr
      subst h3
      have got := index_ok items (n : Int) x hx
      have hxn : items[n]? = some x := by simpa using got.2
      obtain ⟨lt, is⟩ := List.getElem?_eq_some_iff.mp hxn
      have drop_eq : items.drop n = x :: items.drop (n + 1) := by
        rw [List.drop_eq_getElem_cons lt, is]
      rw [IH, drop_eq]
      by_cases A : (n : Int) ≤ k ∧ k < (items.length : Int)
      · have e1 : cutAt items k n = cutAt items k (n + 1) + 1 := by
          unfold cutAt
          rw [if_pos A, if_pos ⟨by omega, A.2⟩]
          omega
        rw [e1, List.eraseIdx_cons_succ]
        rfl
      · have e2 : cutAt items k n = items.length := by
          unfold cutAt; rw [if_neg A]
        have e3 : cutAt items k (n + 1) = items.length := by
          unfold cutAt; rw [if_neg (by omega)]
        have l1 : (x :: List.drop (n + 1) items).length ≤ items.length := by
          simp only [List.length_cons, List.length_drop]; omega
        have l2 : (List.drop (n + 1) items).length ≤ items.length := by
          simp only [List.length_drop]; omega
        rw [e2, e3, List.eraseIdx_of_length_le l1, List.eraseIdx_of_length_le l2]
        rfl

theorem len_eq (l : List Text) : Trellis.length l = (l.length : Int) := rfl

theorem index_nat (l : List Text) (n : Nat) (v : Text) (h : l[n]? = some v) :
    Trellis.index l (n : Int) = some (.ok v) := by
  unfold Trellis.index
  rw [if_neg (show ¬ ((n : Int) < 0) by omega)]
  simp only [Int.toNat_natCast, h]
  rfl

theorem pt_inside (items left : List Text) (k : Int) (hL : left = items.eraseIdx (cutAt items k 0))
    (i : Nat) (hi : i < left.length) (ge : 0 ≤ k ∧ (i : Int) ≥ k) :
    left[i]? = items[i + 1]? ∧ i + 1 < items.length := by
  have klt : k < (items.length : Int) := by
    by_cases hc : k < (items.length : Int)
    · exact hc
    · have c : cutAt items k 0 = items.length := by unfold cutAt; split <;> omega
      rw [c, List.eraseIdx_of_length_le (Nat.le_refl _)] at hL
      subst hL
      omega
  have c : cutAt items k 0 = k.toNat := by unfold cutAt; split <;> omega
  rw [c] at hL
  subst hL
  have g := List.getElem_eraseIdx_of_ge (l := items) (i := k.toNat) (j := i) hi (by omega)
  have bound : i + 1 < items.length := by
    have : (items.eraseIdx k.toNat).length = items.length - 1 := by
      simp only [List.length_eraseIdx]; split <;> omega
    omega
  refine ⟨?_, bound⟩
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem bound, g]

theorem pt_outside (items left : List Text) (k : Int) (hL : left = items.eraseIdx (cutAt items k 0))
    (i : Nat) (hi : i < left.length) (ng : ¬ (0 ≤ k ∧ (i : Int) ≥ k)) :
    left[i]? = items[i]? ∧ i < items.length := by
  by_cases A : 0 ≤ k ∧ k < (items.length : Int)
  · have c : cutAt items k 0 = k.toNat := by unfold cutAt; split <;> omega
    rw [c] at hL
    subst hL
    have below : i < k.toNat := by omega
    have g := List.getElem_eraseIdx_of_lt (l := items) (i := k.toNat) (j := i) hi below
    have bound : i < items.length := by omega
    refine ⟨?_, bound⟩
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem bound, g]
  · have c : cutAt items k 0 = items.length := by unfold cutAt; split <;> omega
    rw [c, List.eraseIdx_of_length_le (Nat.le_refl _)] at hL
    subst hL
    exact ⟨rfl, hi⟩

/-- `movedDown` never gives false: each item left is the one at its place, or the next one. -/
theorem moved_never_false (items left : List Text) (k : Int) (hL : left = items.eraseIdx (cutAt items k 0)) :
    ∀ n : Nat, ∀ b, «claims».«movedDown» items left k (n : Int) = some (.ok b) → b = true := by
  intro n
  refine Steps.upto (P := fun n => ∀ b, «claims».«movedDown» items left k (n : Int) = some (.ok b) → b = true)
    left.length ?past ?step n
  case past =>
    intro n hn b h
    rw [«claims».«movedDown».eq_def] at h
    have hge : (n : Int) ≥ Trellis.length left := by rw [len_eq]; omega
    simp only [decide_eq_true hge, ite_true, pure_bind] at h
    rw [pure_ok] at h
    exact h.symm
  case step =>
    intro n hn ih b h
    rw [«claims».«movedDown».eq_def] at h
    have hlt : ¬ (n : Int) ≥ Trellis.length left := by rw [len_eq]; omega
    simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false, bind_pure] at h
    obtain ⟨x, hx, h1⟩ := (bind_ok _ _ _).mp h
    have hxn : left[n]? = some x := by simpa using (index_ok left n x hx).2
    by_cases hc : 0 ≤ k ∧ (n : Int) ≥ k
    · obtain ⟨hpt, bound⟩ := pt_inside items left k hL n hn hc
      have hk0 : decide (k ≥ 0) = true := decide_eq_true hc.1
      have hkn : decide ((n : Int) ≥ k) = true := decide_eq_true hc.2
      simp only [hk0, hkn, pure_bind, ite_true, if_true, eq_self_iff_true] at h1
      obtain ⟨y, hy, h2⟩ := (bind_ok _ _ _).mp h1
      have yv := add_ok _ _ _ hy
      obtain ⟨z, hz, h3⟩ := (bind_ok _ _ _).mp h2
      have yeq : y = ((n + 1 : Nat) : Int) := by push_cast; omega
      rw [yeq] at hz
      have hzn : items[n + 1]? = some z := by simpa using (index_ok items _ z hz).2
      have xz : x = z := Option.some.inj (by rw [← hxn, hpt, hzn])
      have xz' : (x == z) = true := by rw [xz]; simp
      simp only [xz', ite_true] at h3
      obtain ⟨w, hw, h4⟩ := (bind_ok _ _ _).mp h3
      have wv := add_ok _ _ _ hw
      have wn : w = ((n + 1 : Nat) : Int) := by push_cast; omega
      rw [wn] at h4
      exact ih b h4
    · obtain ⟨hpt, bound⟩ := pt_outside items left k hL n hn hc
      by_cases hk0 : 0 ≤ k
      · have hn' : ¬ (n : Int) ≥ k := fun q => hc ⟨hk0, q⟩
        have d1 : decide (k ≥ 0) = true := decide_eq_true hk0
        have d2 : decide ((n : Int) ≥ k) = false := decide_eq_false hn'
        simp only [d1, d2, pure_bind, Bool.false_eq_true, ite_true, ite_false, if_true, eq_self_iff_true] at h1
        obtain ⟨z, hz, h3⟩ := (bind_ok _ _ _).mp h1
        have hzn : items[n]? = some z := by simpa using (index_ok items _ z hz).2
        have xz : x = z := Option.some.inj (by rw [← hxn, hpt, hzn])
        have xz' : (x == z) = true := by rw [xz]; simp
        simp only [xz', ite_true] at h3
        obtain ⟨w, hw, h4⟩ := (bind_ok _ _ _).mp h3
        have wv := add_ok _ _ _ hw
        have wn : w = ((n + 1 : Nat) : Int) := by push_cast; omega
        rw [wn] at h4
        exact ih b h4
      · have d1 : decide (k ≥ 0) = false := decide_eq_false hk0
        simp only [d1, pure_bind, Bool.false_eq_true, ite_false, if_true, eq_self_iff_true] at h1
        obtain ⟨z, hz, h3⟩ := (bind_ok _ _ _).mp h1
        have hzn : items[n]? = some z := by simpa using (index_ok items _ z hz).2
        have xz : x = z := Option.some.inj (by rw [← hxn, hpt, hzn])
        have xz' : (x == z) = true := by rw [xz]; simp
        simp only [xz', ite_true] at h3
        obtain ⟨w, hw, h4⟩ := (bind_ok _ _ _).mp h3
        have wv := add_ok _ _ _ hw
        have wn : w = ((n + 1 : Nat) : Int) := by push_cast; omega
        rw [wn] at h4
        exact ih b h4


theorem sub_ok' (a b v : Int) (h : Trellis.sub a b = some (.ok v)) : v = a - b := by
  unfold Trellis.sub at h
  exact ((checked_eq_ok _ _).mp h).2.symm

theorem removes_holds (items : List Text) (k : Int) :
    «claims».«removesThatItem» items k ≠ some (.ok false) := by
  intro h
  unfold «claims».«removesThatItem» at h
  cases hw : «specialize».«without» items k 0 with
  | none => simp only [hw, pure_bind, none_bind_M, bind_pure] at h; cases h
  | some r =>
    cases r with
    | error e => simp only [hw, pure_bind, err_bind_M, bind_pure] at h; cases h
    | ok c =>
      have hL := without_spec items k 0 c (by simpa using hw)
      simp only [List.drop_zero] at hL
      simp only [hw, ok_bind, pure_bind, bind_pure] at h
      by_cases hin : 0 ≤ k ∧ k < (items.length : Int)
      · have d1 : decide (k ≥ 0) = true := decide_eq_true hin.1
        have d2 : decide (k < (items.length : Int)) = true := decide_eq_true hin.2
        simp only [len_eq, ge_iff_le, hin.1, hin.2, decide_true, d1, d2, if_true, ite_true, pure_bind, eq_self_iff_true] at h
        obtain ⟨v, hv, h2⟩ := (bind_ok _ _ _).mp h
        have vv := sub_ok' _ _ _ hv
        have cl : (c.length : Int) = items.length - 1 := by
          have c0 : cutAt items k 0 = k.toNat := by unfold cutAt; split <;> omega
          rw [hL, c0, List.length_eraseIdx]
          split <;> omega
        rw [vv] at h2
        simp only [cl, bne_self_eq_false, Bool.false_eq_true, ite_false] at h2
        exact Bool.false_ne_true (moved_never_false items c k hL 0 false (by simpa using h2))
      · have c0 : cutAt items k 0 = items.length := by unfold cutAt; split <;> omega
        have cl : (c.length : Int) = items.length := by
          rw [hL, c0, List.eraseIdx_of_length_le (Nat.le_refl _)]
        simp only [len_eq, ge_iff_le] at h
        by_cases hk0 : 0 ≤ k
        · have hc0 : ¬ (k < (items.length : Int)) := by omega
          simp only [decide_eq_true_eq, hk0, hc0, if_true, ite_true, ite_false, Bool.false_eq_true, pure_bind, not_false_eq_true, not_true_eq_false] at h
          obtain ⟨v, hv, h2⟩ := (bind_ok _ _ _).mp h
          have vv := sub_ok' _ _ _ hv
          rw [vv] at h2
          simp only [cl, Int.sub_zero, bne_self_eq_false, Bool.false_eq_true, ite_false] at h2
          exact Bool.false_ne_true (moved_never_false items c k hL 0 false (by simpa using h2))
        · simp only [decide_eq_true_eq, hk0, if_true, ite_true, ite_false, Bool.false_eq_true, pure_bind, not_false_eq_true] at h
          obtain ⟨v, hv, h2⟩ := (bind_ok _ _ _).mp h
          have vv := sub_ok' _ _ _ hv
          rw [vv] at h2
          simp only [cl, Int.sub_zero, bne_self_eq_false, Bool.false_eq_true, ite_false] at h2
          exact Bool.false_ne_true (moved_never_false items c k hL 0 false (by simpa using h2))

theorem Proof.«claims».«copyLeavesOtherCalls».holds : Claim.«claims».«copyLeavesOtherCalls».holds := by
  intro name given callee words
  exact copyLeaves_holds name given callee words

theorem Proof.«claims».«removesThatItem».holds : Claim.«claims».«removesThatItem».holds := by
  intro items k
  exact removes_holds items k
