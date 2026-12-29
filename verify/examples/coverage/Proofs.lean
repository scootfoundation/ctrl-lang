import Model
open Trellis

abbrev Shape := «exhaust».«Shape»

/-! What the matching functions compute, as plain Lean. -/

mutual
def one : Shape → Shape → Bool
  | .«AnyShape», _ => true
  | .«CaseShape» _ _ _, .«AnyShape» => false
  | .«CaseShape» name args _, .«CaseShape» other inside _ => name == other && row args inside

def row : List Shape → List Shape → Bool
  | [], values => values.isEmpty
  | _ :: _, [] => false
  | p :: ps, v :: vs => one p v && row ps vs
end

def any (rows : List (List Shape)) (values : List Shape) : Bool := rows.any (row · values)

theorem isEmpty_is (values : List Shape) : «coverage».«isEmpty» values = pure values.isEmpty := by
  cases values <;> simp [«coverage».«isEmpty»]

mutual
theorem one_is : (p v : Shape) → «coverage».«oneMatches» p v = pure (one p v)
  | .«AnyShape», v => by rw [«coverage».«oneMatches»]; simp [one]
  | .«CaseShape» name args _, .«AnyShape» => by rw [«coverage».«oneMatches»]; simp [one]
  | .«CaseShape» name args _, .«CaseShape» other inside _ => by
    rw [«coverage».«oneMatches»]
    cases h : name == other <;> simp [one, h, row_is args inside]

theorem row_is : (ps vs : List Shape) → «coverage».«rowMatches» ps vs = pure (row ps vs)
  | [], vs => by rw [«coverage».«rowMatches»]; simp [row, isEmpty_is]
  | p :: ps, [] => by rw [«coverage».«rowMatches»]; simp [row]
  | p :: ps, v :: vs => by
    rw [«coverage».«rowMatches»]
    cases h : one p v <;> simp [row, h, one_is p v, row_is ps vs]
end

theorem any_is (rows : List (List Shape)) (values : List Shape) :
    «coverage».«anyMatches» rows values = pure (any rows values) := by
  induction rows with
  | nil => rw [«coverage».«anyMatches»]; simp [any]
  | cons first others ih =>
    rw [«coverage».«anyMatches»]
    cases h : row first values <;> simp [any, h, row_is, ih]

/-! The arguments of a case in front of the values after it. -/

theorem row_append : (ps args tail rest : List Shape) → ps.length = args.length →
    row (ps ++ tail) (args ++ rest) = (row ps args && row tail rest)
  | [], [], tail, rest, _ => by simp [row]
  | p :: ps, a :: args, tail, rest, h => by
    have := row_append ps args tail rest (by simpa using h)
    simp [row, this, Bool.and_assoc]

theorem row_wildcards : (args tail rest : List Shape) →
    row (List.replicate args.length .«AnyShape» ++ tail) (args ++ rest) = row tail rest
  | [], tail, rest => by simp
  | a :: args, tail, rest => by
    simp [List.replicate_succ, row, one, row_wildcards args tail rest]

theorem anything_is (count : Nat) : ∀ made, «exhaust».«anything» (Int.ofNat count) = some (.ok made) →
    made = List.replicate count .«AnyShape» := by
  induction count with
  | zero =>
    intro made h
    rw [«exhaust».«anything»] at h
    simp [pure_ok] at h
    simp [← h]
  | succ n ih =>
    intro made h
    rw [«exhaust».«anything»] at h
    have positive : (Int.ofNat (n + 1) == 0) = false := by simp; omega
    simp only [positive, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok, pure_ok] at h
    obtain ⟨m, hm, shorter, hs, h⟩ := h
    simp only [Trellis.sub, checked_eq_ok] at hm
    have : m = Int.ofNat n := by
      have := hm.2
      simp only [Int.ofNat_eq_natCast] at this ⊢; omega
    subst this
    rw [ih shorter hs] at h
    simp [← h, List.replicate_succ]

theorem specialise_keeps (name : String) (args rest : List Shape) :
    ∀ rows : List (List Shape),
      «coverage».«rightArity» rows name (Trellis.length args) = some (.ok true) →
      ∀ narrowed, «exhaust».«specialise» rows name (Trellis.length args) = some (.ok narrowed) →
        any narrowed (args ++ rest) = any rows (.«CaseShape» name args [] :: rest) := by
  intro rows
  induction rows with
  | nil =>
    intro _ narrowed h
    rw [«exhaust».«specialise».eq_def] at h
    simp [pure_ok] at h
    simp [h, any, row]
  | cons first others ih =>
    intro arity narrowed h
    rw [«coverage».«rightArity»] at arity
    simp only [bind_pure, pure_bind, bind_ok] at arity
    obtain ⟨here, hhere, arity⟩ := arity
    cases here with
    | false => simp [pure_ok] at arity
    | true =>
    simp only [ite_true, bind_pure] at arity
    have later := ih arity
    rw [«exhaust».«specialise».eq_def] at h
    cases first with
    | nil =>
      simp only [bind_pure, pure_bind] at h
      rw [later narrowed h]
      simp [any, row]
    | cons head tail =>
      cases head with
      | «AnyShape» =>
        simp only [bind_pure, pure_bind, bind_ok, pure_ok] at h
        obtain ⟨wild, hwild, more, hmore, h⟩ := h
        have := anything_is args.length wild hwild
        subst this h
        have both := later more hmore
        simp only [any] at both
        simp [any, row, one, row_wildcards, both]
      | «CaseShape» other inside siblings =>
        simp only [bind_pure, pure_bind, bind_ok] at h
        obtain ⟨more, hmore, h⟩ := h
        have both := later more hmore
        simp only [any] at both
        rw [«exhaust».«matching»] at h
        cases same : other == name with
        | false =>
          simp [same, pure_ok] at h
          subst h
          have : (other == name) = false := same
          simp [any, row, one, this, both]
        | true =>
          have length : inside.length = args.length := by
            rw [«coverage».«headArity»] at hhere
            have : (other != name) = false := by simp [bne, same]
            simp [this, pure_ok, Trellis.length] at hhere
            omega
          simp [same, pure_ok] at h
          subst h
          simp [any, row, one, same, row_append _ _ _ _ length, both]

theorem Proof.«coverage».«specialiseKeepsMatches».holds :
    Claim.«coverage».«specialiseKeepsMatches».holds := by
  intro rows name args rest h
  rw [«coverage».«specialiseKeepsMatches»] at h
  simp only [bind_pure, pure_bind, bind_ok] at h
  obtain ⟨arity, harity, h⟩ := h
  cases arity with
  | false => simp [pure_ok] at h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind, bind_ok] at h
    obtain ⟨narrowed, hn, x, hx, y, hy, h⟩ := h
    rw [any_is, pure_ok] at hx hy
    rw [pure_ok] at h
    subst hx hy
    rw [List.singleton_append, specialise_keeps name args rest rows harity narrowed hn] at h
    simp at h
