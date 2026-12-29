import Model

open Trellis

private theorem enrol_gives (roster : «record ages» (Trellis.Map String Int)) (name : String) (age : Int) :
    «register».«enrol» roster name age = some (.ok («record ages».mk (roster.«ages».set name age))) := rfl

theorem Proof.«claims».«enrolled».always : Claim.«claims».«enrolled».always := by
  intro roster name age _ _
  unfold «claims».«enrolled»
  simp only [enrol_gives, ok_bind, Map.get_set_self]
  show some (Except.ok (age == age)) = some (.ok true)
  simp

theorem Proof.«claims».«othersKept».always : Claim.«claims».«othersKept».always := by
  intro roster name other age _ _
  unfold «claims».«othersKept»
  by_cases same : name = other
  · simp [same]
    rfl
  · have differ : other ≠ name := Ne.symm same
    simp only [enrol_gives, ok_bind, Map.get_set_other _ _ _ _ differ]
    cases found : roster.«ages».get other with
    | none =>
      simp [same]
      rfl
    | some before =>
      simp [same, ok_bind, Map.get_set_other _ _ _ _ differ, found]
      rfl
