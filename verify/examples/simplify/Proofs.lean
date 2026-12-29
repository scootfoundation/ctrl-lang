import Model
open Trellis

abbrev E := «expr».«Expr»

theorem isZero_spec (e : E) : ∃ b, «expr».«isZero» e = pure b ∧ (b = true → e = .«Num» 0) := by
  cases e with
  | «Num» n => exact ⟨n == 0, by simp [«expr».«isZero»], by simp⟩
  | _ => exact ⟨false, by simp [«expr».«isZero»], nofun⟩

theorem zero_value {x v : Int} (h : «expr».«value» (.«Num» 0) x = some (.ok v)) : v = 0 := by
  rw [«expr».«value»] at h
  simp only [pure_bind, pure_ok] at h
  omega

/-- `simplify` never stops, and keeps the value of any expression that has one. -/
theorem simplify_keeps (e : E) (x : Int) :
    ∃ s, «expr».«simplify» e = pure s ∧
      ∀ v, «expr».«value» e x = some (.ok v) → «expr».«value» s x = some (.ok v) := by
  induction e with
  | «Num» n => exact ⟨_, by simp [«expr».«simplify»], fun v h => h⟩
  | «X» => exact ⟨_, by simp [«expr».«simplify»], fun v h => h⟩
  | «Add» a b iha ihb =>
    obtain ⟨sa, ha, va⟩ := iha
    obtain ⟨sb, hb, vb⟩ := ihb
    obtain ⟨za, hza, za0⟩ := isZero_spec sa
    obtain ⟨zb, hzb, zb0⟩ := isZero_spec sb
    refine ⟨if za then sb else if zb then sa else .«Add» sa sb, ?_, ?_⟩
    · rw [«expr».«simplify»]
      cases za <;> cases zb <;> simp [«expr».«add», ha, hb, hza, hzb]
    · intro v h
      rw [«expr».«value»] at h
      simp only [pure_bind, bind_pure, bind_ok] at h
      obtain ⟨p, hp, q, hq, h⟩ := h
      have pa := va _ hp
      have pb := vb _ hq
      simp only [Trellis.add, checked_eq_ok] at h
      cases za
      · cases zb
        · simp only [Bool.false_eq_true, ite_false]
          rw [«expr».«value»]
          simp only [pure_bind, bind_pure, bind_ok]
          exact ⟨p, pa, q, pb, (checked_eq_ok _ _).2 h⟩
        · rw [zb0 rfl] at pb
          have := zero_value pb
          have : p = v := by omega
          subst this
          simpa using pa
      · rw [za0 rfl] at pa
        have := zero_value pa
        have : q = v := by omega
        subst this
        simpa using pb
  | «Sub» a b iha ihb =>
    obtain ⟨sa, ha, va⟩ := iha
    obtain ⟨sb, hb, vb⟩ := ihb
    obtain ⟨zb, hzb, zb0⟩ := isZero_spec sb
    refine ⟨if zb then sa else .«Sub» sa sb, ?_, ?_⟩
    · rw [«expr».«simplify»]
      cases zb <;> simp [«expr».«sub», ha, hb, hzb]
    · intro v h
      rw [«expr».«value»] at h
      simp only [pure_bind, bind_pure, bind_ok] at h
      obtain ⟨p, hp, q, hq, h⟩ := h
      have pa := va _ hp
      have pb := vb _ hq
      simp only [Trellis.sub, checked_eq_ok] at h
      cases zb
      · simp only [Bool.false_eq_true, ite_false]
        rw [«expr».«value»]
        simp only [pure_bind, bind_pure, bind_ok]
        exact ⟨p, pa, q, pb, (checked_eq_ok _ _).2 h⟩
      · rw [zb0 rfl] at pb
        have := zero_value pb
        have : p = v := by omega
        subst this
        simpa using pa
  | «Mul» a b iha ihb =>
    obtain ⟨sa, ha, va⟩ := iha
    obtain ⟨sb, hb, vb⟩ := ihb
    obtain ⟨za, hza, za0⟩ := isZero_spec sa
    obtain ⟨zb, hzb, zb0⟩ := isZero_spec sb
    refine ⟨if za || zb then .«Num» 0 else .«Mul» sa sb, ?_, ?_⟩
    · rw [«expr».«simplify»]
      cases za <;> cases zb <;> simp [«expr».«mul», ha, hb, hza, hzb]
    · intro v h
      rw [«expr».«value»] at h
      simp only [pure_bind, bind_pure, bind_ok] at h
      obtain ⟨p, hp, q, hq, h⟩ := h
      have pa := va _ hp
      have pb := vb _ hq
      simp only [Trellis.mul, checked_eq_ok] at h
      have zero : (p = 0 ∨ q = 0) → «expr».«value» (.«Num» 0) x = some (.ok v) := by
        intro either
        have : v = 0 := by
          rcases either with z | z <;> rw [z] at h <;> simp at h <;> omega
        rw [this, «expr».«value»]
        rfl
      cases za
      · cases zb
        · simp only [Bool.or_self, Bool.false_eq_true, ite_false]
          rw [«expr».«value»]
          simp only [pure_bind, bind_pure, bind_ok]
          exact ⟨p, pa, q, pb, (checked_eq_ok _ _).2 h⟩
        · rw [zb0 rfl] at pb
          simpa using zero (.inr (zero_value pb))
      · rw [za0 rfl] at pa
        simpa using zero (.inl (zero_value pa))

theorem Proof.«claims».«keepsValue».holds : Claim.«claims».«keepsValue».holds := by
  intro e x h
  obtain ⟨s, hs, keeps⟩ := simplify_keeps e x
  rw [«claims».«keepsValue», hs] at h
  simp only [pure_bind, bind_pure, bind_ok, pure_ok] at h
  obtain ⟨p, hp, q, hq, different⟩ := h
  rw [keeps q hq] at hp
  cases hp
  simp at different
