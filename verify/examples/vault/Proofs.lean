import Model
open Trellis

abbrev Acct := «record balance status» Int «vault».«Status»

/-- What every account the machine makes has to meet. -/
def Good (a : Acct) : Prop :=
  0 ≤ a.«balance» ∧ a.«balance» ≤ 100 ∧ (a.«status» = .«Frozen» → 0 < a.«balance»)

theorem checked_ok (n : Int) (h1 : -100 ≤ n) (h2 : n ≤ 200) : checked n = pure n := by
  unfold checked smallest largest; rw [ite_eq_left]; omega

theorem step_good (a : Acct) (e : «vault».«Event») (ha : Good a) (he : «vault».«Event».«well formed» e) :
    ∃ t, «vault».«step» a e = pure t ∧ Good t := by
  obtain ⟨b, s⟩ := a
  obtain ⟨h0, h1, hf⟩ := ha
  simp only at h0 h1 hf
  cases s <;> cases e <;> simp only [«vault».«Event».«well formed»] at he <;>
    simp [«vault».«step», «vault».«deposit», «vault».«withdraw», «vault».«freeze», Trellis.add, Trellis.sub]
  all_goals (try simp (disch := omega) only [checked_ok, pure_bind])
  all_goals (repeat' split)
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals simp_all [Good]
  all_goals omega

theorem reached_good (s : Acct) (h : Claim.«claims».«frozenHasMoney».Reached s) : Good s := by
  induction h with
  | start s h =>
    simp only [«vault».«start», pure_ok] at h
    subst h; simp [Good]
  | step s e t _ he hs ih =>
    obtain ⟨t', ht, good⟩ := step_good s e ih he
    rw [ht, pure_ok] at hs; exact hs ▸ good

theorem Proof.«claims».«frozenHasMoney».always : Claim.«claims».«frozenHasMoney».always := by
  refine ⟨⟨_, rfl⟩, ?_, ?_⟩
  · intro s e hs he
    obtain ⟨t, ht, _⟩ := step_good s e (reached_good s hs) he
    exact ⟨t, ht⟩
  · intro s hs
    obtain ⟨b, st⟩ := s
    have h := reached_good _ hs
    cases st <;> simp_all [«claims».«hasMoney», Good] <;> rfl

theorem Proof.«claims».«frozenBalanceStays».always : Claim.«claims».«frozenBalanceStays».always := by
  intro a e _ _
  obtain ⟨b, s⟩ := a
  cases s <;> cases e <;>
    simp [«claims».«frozenBalanceStays», «vault».«step»] <;> rfl

