import Model
set_option linter.unusedSimpArgs false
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

theorem isEmpty_is (values : List Shape) : «claims».«isEmpty» values = pure values.isEmpty := by
  cases values <;> simp [«claims».«isEmpty»]

mutual
theorem one_is : (p v : Shape) → «claims».«oneMatches» p v = pure (one p v)
  | .«AnyShape», v => by rw [«claims».«oneMatches»]; simp [one]
  | .«CaseShape» name args _, .«AnyShape» => by rw [«claims».«oneMatches»]; simp [one]
  | .«CaseShape» name args _, .«CaseShape» other inside _ => by
    rw [«claims».«oneMatches»]
    cases h : name == other <;> simp [one, h, row_is args inside]

theorem row_is : (ps vs : List Shape) → «claims».«rowMatches» ps vs = pure (row ps vs)
  | [], vs => by rw [«claims».«rowMatches»]; simp [row, isEmpty_is]
  | p :: ps, [] => by rw [«claims».«rowMatches»]; simp [row]
  | p :: ps, v :: vs => by
    rw [«claims».«rowMatches»]
    cases h : one p v <;> simp [row, h, one_is p v, row_is ps vs]
end

theorem any_is (rows : List (List Shape)) (values : List Shape) :
    «claims».«anyMatches» rows values = pure (any rows values) := by
  induction rows with
  | nil => rw [«claims».«anyMatches»]; simp [any]
  | cons first others ih =>
    rw [«claims».«anyMatches»]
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

theorem specialise_keeps (name : Text) (args rest : List Shape) :
    ∀ rows : List (List Shape),
      «claims».«rightArity» rows name (Trellis.length args) = some (.ok true) →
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
    rw [«claims».«rightArity»] at arity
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
            rw [«claims».«headArity»] at hhere
            have : (other != name) = false := by simp [bne, same]
            simp [this, pure_ok, Trellis.length] at hhere
            omega
          simp [same, pure_ok] at h
          subst h
          simp [any, row, one, same, row_append _ _ _ _ length, both]

theorem Proof.«claims».«specialiseKeepsMatches».holds :
    Claim.«claims».«specialiseKeepsMatches».holds := by
  intro rows name args rest h
  rw [«claims».«specialiseKeepsMatches»] at h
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

/-! ## `useful` misses no case

What `claims.trl` says a type, a pattern and a value are, as propositions, and
then the proof, by induction on the recursion of `useful` itself. -/

abbrev Case := «record name takes» Text (List Int)
abbrev Sib := «record arity name» Int Text
abbrev Types := List (List Case)

def casesAt (types : Types) (at' : Int) : List Case :=
  if 0 ≤ at' then (types[at'.toNat]?).getD [] else []

def find (cases : List Case) (name : Text) : Option Case := cases.find? (fun c => c.«name» == name)

theorem casesOf_is (types : Types) (at' : Int) :
    «claims».«casesOf» types at' = some (.ok (casesAt types at')) := by
  unfold «claims».«casesOf» casesAt
  by_cases low : 0 ≤ at'
  · by_cases high : at' < Trellis.length types
    · have inside : at'.toNat < types.length := by
        simp only [Trellis.length, Int.ofNat_eq_natCast] at high; omega
      have low' : ¬ at' < 0 := by omega
      simp [low, high, Trellis.index, low', List.getElem?_eq_getElem inside] <;> rfl
    · have outside : types.length ≤ at'.toNat := by
        simp only [Trellis.length, Int.ofNat_eq_natCast] at high; omega
      simp [low, high, List.getElem?_eq_none outside] <;> rfl
  · simp [low] <;> rfl

/-- An `&&` of two calls, as the translation writes it once simplified. -/
def thenM (x y : M Bool) : M Bool := x >>= fun a => if a then y else pure false

theorem both_true (x y : M Bool) :
    thenM x y = some (.ok true) ↔ x = some (.ok true) ∧ y = some (.ok true) := by
  simp only [thenM, bind_ok]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a
    · simp [pure_ok] at h
    · exact ⟨ha, by simpa using h⟩
  · rintro ⟨hx, hy⟩
    exact ⟨true, hx, by simpa using hy⟩

theorem patternsFit_cons (types : Types) (p : Shape) (ps : List Shape) (columns : List Int)
    (h : «claims».«patternsFit» types (p :: ps) columns = some (.ok true)) :
    ∃ c cs, columns = c :: cs ∧ «claims».«patternFits» types p (casesAt types c) = some (.ok true) ∧
      «claims».«patternsFit» types ps cs = some (.ok true) := by
  rw [«claims».«patternsFit».eq_def] at h
  cases columns with
  | nil => simp [pure_ok] at h
  | cons c cs =>
    simp only [bind_pure, pure_bind, casesOf_is] at h
    try simp only [bind_pure, pure_bind] at h
    change thenM («claims».«patternFits» types p (casesAt types c))
      («claims».«patternsFit» types ps cs) = some (.ok true) at h
    exact ⟨c, cs, rfl, (both_true _ _).1 h⟩

theorem patternsFit_join (types : Types) (p : Shape) (ps : List Shape) (c : Int) (cs : List Int)
    (first : «claims».«patternFits» types p (casesAt types c) = some (.ok true))
    (rest : «claims».«patternsFit» types ps cs = some (.ok true)) :
    «claims».«patternsFit» types (p :: ps) (c :: cs) = some (.ok true) := by
  rw [«claims».«patternsFit».eq_def]
  simp only [bind_pure, pure_bind, casesOf_is]
  try simp only [bind_pure, pure_bind]
  change thenM («claims».«patternFits» types p (casesAt types c))
    («claims».«patternsFit» types ps cs) = some (.ok true)
  exact (both_true _ _).2 ⟨first, rest⟩

theorem patternsFit_nil (types : Types) (ps : List Shape)
    (h : «claims».«patternsFit» types ps [] = some (.ok true)) : ps = [] := by
  cases ps with
  | nil => rfl
  | cons p ps => obtain ⟨_, _, same, _⟩ := patternsFit_cons types p ps [] h; cases same

theorem patternsFit_length (types : Types) : ∀ (ps : List Shape) (columns : List Int),
    «claims».«patternsFit» types ps columns = some (.ok true) → ps.length = columns.length := by
  intro ps
  induction ps with
  | nil =>
    intro columns h
    rw [«claims».«patternsFit».eq_def] at h
    cases columns <;> simp [pure_ok] at h ⊢
  | cons p ps ih =>
    intro columns h
    obtain ⟨c, cs, rfl, _, rest⟩ := patternsFit_cons types p ps columns h
    simp [ih cs rest]

theorem patternsFit_append (types : Types) (more : List Shape) (tail : List Int)
    (after : «claims».«patternsFit» types more tail = some (.ok true)) :
    ∀ (ps : List Shape) (columns : List Int), «claims».«patternsFit» types ps columns = some (.ok true) →
      «claims».«patternsFit» types (ps ++ more) (columns ++ tail) = some (.ok true) := by
  intro ps
  induction ps with
  | nil =>
    intro columns h
    have := patternsFit_length types [] columns h
    cases columns with
    | nil => simpa using after
    | cons _ _ => simp at this
  | cons p ps ih =>
    intro columns h
    obtain ⟨c, cs, rfl, first, rest⟩ := patternsFit_cons types p ps columns h
    exact patternsFit_join types p _ c _ first (ih cs rest)

theorem wildcards_fit (types : Types) : ∀ columns : List Int,
    «claims».«patternsFit» types (List.replicate columns.length .«AnyShape») columns = some (.ok true)
  | [] => by rw [«claims».«patternsFit».eq_def]; simp [pure_ok]
  | c :: cs => by
    refine patternsFit_join types _ _ c cs ?_ (wildcards_fit types cs)
    rw [«claims».«patternFits».eq_def]; simp [pure_ok]

theorem argsFit (types : Types) (name : Text) (args : List Shape) : ∀ cases : List Case,
    «claims».«patternArgsFit» types name args cases = some (.ok true) →
    ∃ k, find cases name = some k ∧ «claims».«patternsFit» types args k.«takes» = some (.ok true) := by
  intro cases
  induction cases with
  | nil => intro h; rw [«claims».«patternArgsFit».eq_def] at h; simp [pure_ok] at h
  | cons first rest ih =>
    intro h
    rw [«claims».«patternArgsFit».eq_def] at h
    cases same : first.«name» == name
    · simp only [same, bind_pure, pure_bind, Bool.false_eq_true, ite_false] at h
      obtain ⟨k, found, fits⟩ := ih h
      exact ⟨k, by simp only [find, List.find?_cons, same]; exact found, fits⟩
    · simp only [same, bind_pure, pure_bind, ite_true] at h
      exact ⟨first, by simp [find, same], h⟩

/-- A case pattern that fits has the name of a case of the type, and lists all of them. -/
theorem caseFit (types : Types) (name : Text) (args : List Shape) (sibs : List Sib) (cases : List Case)
    (h : «claims».«patternFits» types (.«CaseShape» name args sibs) cases = some (.ok true)) :
    «claims».«lists» sibs cases = some (.ok true) ∧
    ∃ k, find cases name = some k ∧ «claims».«patternsFit» types args k.«takes» = some (.ok true) := by
  rw [«claims».«patternFits».eq_def] at h
  try simp only [bind_pure, pure_bind] at h
  change thenM («claims».«lists» sibs cases)
    («claims».«patternArgsFit» types name args cases) = some (.ok true) at h
  have both := (both_true _ _).1 h
  exact ⟨both.1, argsFit types name args cases both.2⟩

theorem valueArgs (types : Types) (name : Text) (args : List Shape) : ∀ cases : List Case,
    «claims».«valueArgsFit» types name args cases = some (.ok true) →
    ∃ k, find cases name = some k ∧ «claims».«valuesFit» types args k.«takes» = some (.ok true) := by
  intro cases
  induction cases with
  | nil => intro h; rw [«claims».«valueArgsFit».eq_def] at h; simp [pure_ok] at h
  | cons first rest ih =>
    intro h
    rw [«claims».«valueArgsFit».eq_def] at h
    cases same : first.«name» == name
    · simp only [same, bind_pure, pure_bind, Bool.false_eq_true, ite_false] at h
      obtain ⟨k, found, fits⟩ := ih h
      exact ⟨k, by simp only [find, List.find?_cons, same]; exact found, fits⟩
    · simp only [same, bind_pure, pure_bind, ite_true] at h
      exact ⟨first, by simp [find, same], h⟩

theorem valuesFit_cons (types : Types) (v : Shape) (vs : List Shape) (columns : List Int)
    (h : «claims».«valuesFit» types (v :: vs) columns = some (.ok true)) :
    ∃ c cs, columns = c :: cs ∧ «claims».«valueFits» types v (casesAt types c) = some (.ok true) ∧
      «claims».«valuesFit» types vs cs = some (.ok true) := by
  rw [«claims».«valuesFit».eq_def] at h
  cases columns with
  | nil => simp [pure_ok] at h
  | cons c cs =>
    simp only [bind_pure, pure_bind, casesOf_is] at h
    try simp only [bind_pure, pure_bind] at h
    change thenM («claims».«valueFits» types v (casesAt types c))
      («claims».«valuesFit» types vs cs) = some (.ok true) at h
    exact ⟨c, cs, rfl, (both_true _ _).1 h⟩

theorem valuesFit_append (types : Types) (more : List Shape) (tail : List Int)
    (after : «claims».«valuesFit» types more tail = some (.ok true)) :
    ∀ (vs : List Shape) (columns : List Int), «claims».«valuesFit» types vs columns = some (.ok true) →
      «claims».«valuesFit» types (vs ++ more) (columns ++ tail) = some (.ok true) ∧ vs.length = columns.length := by
  intro vs
  induction vs with
  | nil =>
    intro columns h
    cases columns with
    | nil => exact ⟨by simpa using after, rfl⟩
    | cons c cs => rw [«claims».«valuesFit».eq_def] at h; simp [pure_ok] at h
  | cons v vs ih =>
    intro columns h
    obtain ⟨c, cs, rfl, first, rest⟩ := valuesFit_cons types v vs columns h
    have later := ih cs rest
    refine ⟨?_, by simp [later.2]⟩
    rw [List.cons_append, List.cons_append, «claims».«valuesFit».eq_def]
    simp only [bind_pure, pure_bind, casesOf_is]
    try simp only [bind_pure, pure_bind]
    change thenM («claims».«valueFits» types v (casesAt types c))
      («claims».«valuesFit» types (vs ++ more) (cs ++ tail)) = some (.ok true)
    exact (both_true _ _).2 ⟨first, later.1⟩

/-- Rows that all fit the columns. -/
def Fit (types : Types) (rows : List (List Shape)) (columns : List Int) : Prop :=
  ∀ r ∈ rows, «claims».«patternsFit» types r columns = some (.ok true)

theorem rowsFit_is (types : Types) (columns : List Int) : ∀ rows : List (List Shape),
    «claims».«rowsFit» types rows columns = some (.ok true) → Fit types rows columns := by
  intro rows
  induction rows with
  | nil => intro _ r member; cases member
  | cons first others ih =>
    intro h
    rw [«claims».«rowsFit».eq_def] at h
    try simp only [bind_pure, pure_bind] at h
    change thenM («claims».«patternsFit» types first columns)
      («claims».«rowsFit» types others columns) = some (.ok true) at h
    have both := (both_true _ _).1 h
    intro r member
    cases member with
    | head => exact both.1
    | tail _ later => exact ih both.2 r later

/-! What `specialise` and `defaultRows` give. -/

theorem specialise_fit (types : Types) (name : Text) (k : Case) (column : Int) (cs : List Int)
    (arity : Nat) (is : arity = k.«takes».length) (found : find (casesAt types column) name = some k) :
    ∀ rows, Fit types rows (column :: cs) →
      ∀ narrowed, «exhaust».«specialise» rows name (Int.ofNat arity) = some (.ok narrowed) →
        Fit types narrowed (k.«takes» ++ cs) ∧
        «claims».«rightArity» rows name (Int.ofNat arity) = some (.ok true) := by
  intro rows
  induction rows with
  | nil =>
    intro _ narrowed h
    rw [«exhaust».«specialise».eq_def] at h
    simp [pure_ok] at h
    subst h
    refine ⟨fun r member => (by cases member), ?_⟩
    rw [«claims».«rightArity».eq_def]; simp [pure_ok]
  | cons first others ih =>
    intro fit narrowed h
    have fitFirst := fit first List.mem_cons_self
    have fitOthers : Fit types others (column :: cs) := fun r member => fit r (List.mem_cons_of_mem _ member)
    cases first with
    | nil => have := patternsFit_length types [] _ fitFirst; simp at this
    | cons head tail =>
      obtain ⟨c, cs', same, headFits, tailFits⟩ := patternsFit_cons types head tail _ fitFirst
      cases same
      rw [«exhaust».«specialise».eq_def] at h
      have right : ∀ (here : «claims».«headArity» (head :: tail) name (Int.ofNat arity) = some (.ok true)),
          «claims».«rightArity» others name (Int.ofNat arity) = some (.ok true) →
          «claims».«rightArity» (((head :: tail)) :: others) name (Int.ofNat arity) = some (.ok true) := by
        intro here later
        rw [«claims».«rightArity».eq_def]
        try simp only [bind_pure, pure_bind]
        change thenM («claims».«headArity» (head :: tail) name (Int.ofNat arity))
          («claims».«rightArity» others name (Int.ofNat arity)) = some (.ok true)
        exact (both_true _ _).2 ⟨here, later⟩
      cases head with
      | «AnyShape» =>
        simp only [bind_pure, pure_bind, bind_ok, pure_ok] at h
        obtain ⟨wild, hwild, more, hmore, h⟩ := h
        have := anything_is arity wild hwild
        subst this h
        have later := ih fitOthers more hmore
        refine ⟨?_, right ?_ later.2⟩
        · intro r member
          cases member with
          | head =>
            rw [is]
            exact patternsFit_append types tail cs tailFits _ _ (wildcards_fit types k.«takes»)
          | tail _ m => exact later.1 r m
        · rw [«claims».«headArity».eq_def]; simp [pure_ok]
      | «CaseShape» other inside sibs =>
        simp only [bind_pure, pure_bind, bind_ok] at h
        obtain ⟨more, hmore, h⟩ := h
        have later := ih fitOthers more hmore
        rw [«exhaust».«matching».eq_def] at h
        cases eq : other == name
        · simp [eq, pure_ok] at h
          subst h
          refine ⟨later.1, right ?_ later.2⟩
          rw [«claims».«headArity».eq_def]
          have : (other != name) = true := by simp [bne, eq]
          simp [this, pure_ok]
        · simp [eq, pure_ok] at h
          subst h
          have named : other = name := by simpa using eq
          obtain ⟨_, k', found', insideFits⟩ := caseFit types other inside sibs _ headFits
          rw [named, found] at found'
          cases found'
          have length := patternsFit_length types inside _ insideFits
          refine ⟨?_, right ?_ later.2⟩
          · intro r member
            cases member with
            | head => exact patternsFit_append types tail cs tailFits _ _ insideFits
            | tail _ m => exact later.1 r m
          · rw [«claims».«headArity».eq_def]
            have : (other != name) = false := by simp [bne, eq]
            simp [this, pure_ok, Trellis.length, length, is]

theorem default_rows (types : Types) (column : Int) (cs : List Int) (values : List Shape) (v : Shape) :
    ∀ rows, Fit types rows (column :: cs) →
      ∀ narrowed, «exhaust».«defaultRows» rows = some (.ok narrowed) →
        Fit types narrowed cs ∧ (any narrowed values = true → any rows (v :: values) = true) := by
  intro rows
  induction rows with
  | nil =>
    intro _ narrowed h
    rw [«exhaust».«defaultRows».eq_def] at h
    simp [pure_ok] at h
    subst h
    exact ⟨fun r member => (by cases member), fun h => by simp [any] at h⟩
  | cons first others ih =>
    intro fit narrowed h
    have fitFirst := fit first List.mem_cons_self
    have fitOthers : Fit types others (column :: cs) := fun r member => fit r (List.mem_cons_of_mem _ member)
    cases first with
    | nil => have := patternsFit_length types [] _ fitFirst; simp at this
    | cons head tail =>
      obtain ⟨c, cs', same, _, tailFits⟩ := patternsFit_cons types head tail _ fitFirst
      cases same
      rw [«exhaust».«defaultRows».eq_def] at h
      cases head with
      | «AnyShape» =>
        simp only [bind_pure, pure_bind, bind_ok, pure_ok] at h
        obtain ⟨more, hmore, h⟩ := h
        subst h
        have later := ih fitOthers more hmore
        refine ⟨?_, ?_⟩
        · intro r member
          cases member with
          | head => exact tailFits
          | tail _ m => exact later.1 r m
        · intro matched
          simp only [any, List.singleton_append, List.any_cons, Bool.or_eq_true] at matched ⊢
          cases matched with
          | inl m => exact Or.inl (by simp [row, one, m])
          | inr m => exact Or.inr (by have := later.2 (by simpa [any] using m); simpa [any] using this)
      | «CaseShape» other inside sibs =>
        simp only [bind_pure, pure_bind] at h
        have later := ih fitOthers narrowed h
        refine ⟨later.1, fun matched => ?_⟩
        have := later.2 matched
        simp only [any, List.any_cons, Bool.or_eq_true] at this ⊢
        exact Or.inr this

/-- No value of the types that `vector` matches is left unmatched by `rows`. -/
def Covered (rows : List (List Shape)) (vector : List Shape) : Prop :=
  ∀ (types : Types) (columns : List Int) (values : List Shape),
    Fit types rows columns → «claims».«patternsFit» types vector columns = some (.ok true) →
    «claims».«valuesFit» types values columns = some (.ok true) →
    row vector values = true → any rows values = true

/-- The step both a case in `vector` and a case tried for `_` come to. -/
theorem through_case (rows narrowed : List (List Shape)) (name : Text) (args rest : List Shape)
    (types : Types) (column : Int) (cs : List Int) (k : Case) (vargs vs : List Shape)
    (sibs : List Sib)
    (found : find (casesAt types column) name = some k)
    (fit : Fit types rows (column :: cs))
    (length : args.length = k.«takes».length)
    (vfit : «claims».«valuesFit» types vargs k.«takes» = some (.ok true))
    (rest_values : «claims».«valuesFit» types vs cs = some (.ok true))
    (special : «exhaust».«specialise» rows name (Trellis.length args) = some (.ok narrowed))
    (patterns : «claims».«patternsFit» types (args ++ rest) (k.«takes» ++ cs) = some (.ok true))
    (matched : row args vargs = true) (matched_rest : row rest vs = true)
    (covered : Covered narrowed (args ++ rest)) :
    any rows (.«CaseShape» name vargs sibs :: vs) = true := by
  have joined := valuesFit_append types vs cs rest_values vargs _ vfit
  have same_length : vargs.length = args.length := by rw [joined.2, length]
  have special' : «exhaust».«specialise» rows name (Int.ofNat args.length) = some (.ok narrowed) := special
  have narrow := specialise_fit types name k column cs args.length length found rows fit narrowed special'
  have all := covered types (k.«takes» ++ cs) (vargs ++ vs) narrow.1 patterns joined.1
    (by rw [row_append args vargs rest vs same_length.symm, matched, matched_rest]; rfl)
  have kept := specialise_keeps name vargs vs rows
    (by simpa [Trellis.length, same_length] using narrow.2)
    narrowed (by simpa [Trellis.length, same_length] using special)
  rw [kept] at all
  have siblings : any rows (.«CaseShape» name vargs sibs :: vs) = any rows (.«CaseShape» name vargs [] :: vs) := by
    have alike : ∀ p : Shape, one p (.«CaseShape» name vargs sibs) = one p (.«CaseShape» name vargs []) := by
      intro p; cases p <;> simp [one]
    have rows_alike : ∀ r : List Shape,
        row r (.«CaseShape» name vargs sibs :: vs) = row r (.«CaseShape» name vargs [] :: vs) := by
      intro r; cases r <;> simp [row, alike]
    simp [any, rows_alike]
  rw [siblings]; exact all

open Lean.Order in
theorem admissible_none {α β : Type} (Q : α → β → Prop) :
    admissible (fun f : α → β → M (Option (List Shape)) => ∀ a b, f a b = some (Except.ok none) → Q a b) :=
  admissible_pi_apply (fun a (g : β → M (Option (List Shape))) => ∀ b, g b = some (Except.ok none) → Q a b) (fun a =>
    admissible_pi_apply (fun b (r : M (Option (List Shape))) => r = some (Except.ok none) → Q a b) (fun b =>
      Option.admissible_eq_some (Q a b) (Except.ok none)))

open Lean.Order in
theorem admissible_none_of_four {α β γ δ : Type} (Q : α → β → γ → δ → Prop) :
    admissible (fun f : α → β → γ → δ → M (Option (List Shape)) =>
      ∀ a b c d, f a b c d = some (Except.ok none) → Q a b c d) :=
  admissible_pi_apply (fun a (g : β → γ → δ → M (Option (List Shape))) => ∀ b c d, g b c d = some (Except.ok none) → Q a b c d) (fun a =>
    admissible_pi_apply (fun b (g : γ → δ → M (Option (List Shape))) => ∀ c d, g c d = some (Except.ok none) → Q a b c d) (fun b =>
      admissible_pi_apply (fun c (g : δ → M (Option (List Shape))) => ∀ d, g d = some (Except.ok none) → Q a b c d) (fun c =>
        admissible_pi_apply (fun d (r : M (Option (List Shape))) => r = some (Except.ok none) → Q a b c d) (fun d =>
          Option.admissible_eq_some (Q a b c d) (Except.ok none)))))

theorem rebuild_none (found : Option (List Shape)) (name : Text) (arity : Int) (sibs : List Sib)
    (h : «exhaust».«rebuild» found name arity sibs = some (.ok none)) : found = none := by
  rw [«exhaust».«rebuild».eq_def] at h
  cases found with
  | none => rfl
  | some values =>
    simp only [bind_pure, pure_bind, bind_ok, pure_ok] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h

theorem siblings_fit (types : Types) (column : Int) (cs : List Int) : ∀ rows, Fit types rows (column :: cs) →
    ∀ sibs, «exhaust».«siblingsOf» rows = some (.ok sibs) →
      sibs = [] ∨ «claims».«lists» sibs (casesAt types column) = some (.ok true) := by
  intro rows
  induction rows with
  | nil =>
    intro _ sibs h
    rw [«exhaust».«siblingsOf».eq_def] at h
    simp [pure_ok] at h
    exact Or.inl h
  | cons first others ih =>
    intro fit sibs h
    have fitFirst := fit first List.mem_cons_self
    have fitOthers : Fit types others (column :: cs) := fun r member => fit r (List.mem_cons_of_mem _ member)
    cases first with
    | nil => have := patternsFit_length types [] _ fitFirst; simp at this
    | cons head tail =>
      obtain ⟨c, cs', same, headFits, _⟩ := patternsFit_cons types head tail _ fitFirst
      cases same
      rw [«exhaust».«siblingsOf».eq_def] at h
      cases head with
      | «AnyShape» =>
        simp only [bind_pure, pure_bind] at h
        exact ih fitOthers sibs h
      | «CaseShape» name args found =>
        simp only [bind_pure, pure_bind, pure_ok] at h
        subst h
        exact Or.inr (caseFit types name args found _ headFits).1

theorem listed (name : Text) (k : Case) : ∀ (cases : List Case) (sibs : List Sib),
    «claims».«lists» sibs cases = some (.ok true) → find cases name = some k →
    ∃ i : Nat, ∃ s : Sib, sibs[i]? = some s ∧ s.«name» = name ∧ s.«arity» = Int.ofNat k.«takes».length := by
  intro cases
  induction cases with
  | nil => intro sibs _ found; simp [find] at found
  | cons first rest ih =>
    intro sibs h found
    rw [«claims».«lists».eq_def] at h
    cases sibs with
    | nil => simp [pure_ok] at h
    | cons sibling more =>
      simp only [bind_pure, pure_bind] at h
      cases names : sibling.«name» == first.«name»
      · simp [names, pure_ok] at h
      · simp only [names, ite_true, bind_pure, pure_bind] at h
        cases arities : sibling.«arity» == Trellis.length first.«takes»
        · simp [arities, pure_ok] at h
        · simp only [arities, ite_true, bind_pure, pure_bind] at h
          cases same : first.«name» == name
          · have found' : find rest name = some k := by
              simpa only [find, List.find?_cons, same] using found
            obtain ⟨i, s, at_i, named, arity⟩ := ih more h found'
            exact ⟨i + 1, s, by simpa using at_i, named, arity⟩
          · have : first = k := by simpa [find, same] using found
            subst this
            have n1 : sibling.«name» = first.«name» := by simpa using names
            have n2 : first.«name» = name := by simpa using same
            exact ⟨0, sibling, rfl, n1.trans n2, by simpa [Trellis.length] using arities⟩

/-- When `useful` finds nothing missed, nothing is. Its `_` step and its round of the cases each
promise the same of what they are given. -/
theorem useful_covers : ∀ rows vector, «exhaust».«useful» rows vector = some (.ok none) → Covered rows vector := by
  refine «exhaust».«useful».fixpoint_induct
    (motive_1 := fun tryEach => ∀ rows rest siblings at', tryEach rows rest siblings at' = some (.ok none) →
      ∀ i : Nat, at' ≤ Int.ofNat i → ∀ s, siblings[i]? = some s → ∀ n : Nat, s.«arity» = Int.ofNat n →
        ∃ narrowed, «exhaust».«specialise» rows s.«name» s.«arity» = some (.ok narrowed) ∧
          Covered narrowed (List.replicate n .«AnyShape» ++ rest))
    (motive_2 := fun useful => ∀ rows vector, useful rows vector = some (.ok none) → Covered rows vector)
    (motive_3 := fun usefulAny => ∀ rows rest, usefulAny rows rest = some (.ok none) →
      Covered rows (.«AnyShape» :: rest))
    (admissible_none_of_four _) (admissible_none _) (admissible_none _) ?tried ?vector ?wildcard
  case tried =>
    intro tryEach useful triedIH usefulIH rows rest siblings at' h i low s at_i n arity
    have inside : i < siblings.length := by
      rcases Nat.lt_or_ge i siblings.length with less | more
      · exact less
      · rw [List.getElem?_eq_none more] at at_i; cases at_i
    have not_done : decide (at' ≥ Trellis.length siblings) = false := by
      apply decide_eq_false
      simp only [Trellis.length, Int.ofNat_eq_natCast] at low ⊢
      omega
    simp only [not_done, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok] at h
    obtain ⟨one', hone, narrowed, hnarrow, wild, hwild, found, hfound, h⟩ := h
    have positive : 0 ≤ at' := by
      rcases Int.lt_or_le at' 0 with neg | ok
      · simp [Trellis.index, neg] at hone; cases hone
      · exact ok
    have this_one : siblings[at'.toNat]? = some one' := by
      have nn : ¬ at' < 0 := by omega
      unfold Trellis.index at hone
      simp only [nn, ite_false] at hone
      split at hone
      · rename_i value same; rw [same]; simp [pure_ok] at hone; rw [hone]
      · cases hone
    cases found with
    | some values =>
      simp only [bind_pure] at h
      have := rebuild_none _ _ _ _ h
      cases this
    | none =>
      simp only [bind_pure, pure_bind, bind_ok] at h
      obtain ⟨next, hnext, h⟩ := h
      simp only [Trellis.add, checked_eq_ok] at hnext
      by_cases here : at' = Int.ofNat i
      · have : one' = s := by
          rw [here] at this_one
          simp only [Int.ofNat_eq_natCast, Int.toNat_natCast] at this_one
          rw [at_i] at this_one
          exact (Option.some.inj this_one).symm
        subst this
        refine ⟨narrowed, hnarrow, ?_⟩
        rw [arity] at hwild
        rw [← anything_is n wild hwild]
        exact usefulIH _ _ hfound
      · have later : next ≤ Int.ofNat i := by
          simp only [Int.ofNat_eq_natCast] at low here ⊢; omega
        exact triedIH rows rest siblings next h i later s at_i n arity
  case vector =>
    intro useful usefulAny usefulIH anyIH rows vector h types columns values fit patterns valued matched
    cases vector with
    | nil =>
      simp only [bind_pure] at h
      have some_row : rows ≠ [] := by
        intro none
        subst none
        rw [«exhaust».«emptyWhenNoRows».eq_def] at h
        simp [Trellis.length, pure_ok] at h
      have no_columns : columns = [] := by
        have := patternsFit_length types [] columns patterns
        cases columns <;> simp_all
      have no_values : values = [] := by
        cases values with
        | nil => rfl
        | cons v vs => simp [row] at matched
      cases rows with
      | nil => exact absurd rfl some_row
      | cons first others =>
        have : first = [] := patternsFit_nil types first (no_columns ▸ fit first List.mem_cons_self)
        simp [any, this, no_values, row]
    | cons head rest =>
      obtain ⟨column, cs, rfl, headFits, restFits⟩ := patternsFit_cons types head rest columns patterns
      cases head with
      | «AnyShape» =>
        simp only [bind_pure] at h
        exact anyIH rows rest h types (column :: cs) values fit patterns valued matched
      | «CaseShape» name args sibs =>
        simp only [bind_pure, pure_bind, bind_ok] at h
        obtain ⟨narrowed, hnarrow, found, hfound, h⟩ := h
        have none := rebuild_none _ _ _ _ h
        subst none
        cases values with
        | nil => simp [row] at matched
        | cons v vs =>
          obtain ⟨c, cs', same, valueHead, valueRest⟩ := valuesFit_cons types v vs _ valued
          cases same
          simp only [row, Bool.and_eq_true] at matched
          cases v with
          | «AnyShape» => simp [one] at matched
          | «CaseShape» other vargs vsibs =>
            simp only [one, Bool.and_eq_true] at matched
            have named : name = other := by simpa using matched.1.1
            subst named
            obtain ⟨_, k, found_k, argsFit_k⟩ := caseFit types name args sibs _ headFits
            rw [«claims».«valueFits».eq_def] at valueHead
            simp only [bind_pure] at valueHead
            obtain ⟨k', found_k', vargsFit⟩ := valueArgs types name vargs _ valueHead
            rw [found_k] at found_k'
            cases found_k'
            exact through_case rows narrowed name args rest types column cs k vargs vs vsibs found_k fit
              (patternsFit_length types args _ argsFit_k) vargsFit valueRest hnarrow
              (patternsFit_append types rest cs restFits args _ argsFit_k) matched.1.2 matched.2
              (usefulIH _ _ hfound)
  case wildcard =>
    intro tryEach useful triedIH usefulIH rows rest h types columns values fit patterns valued matched
    obtain ⟨column, cs, rfl, _, restFits⟩ := patternsFit_cons types _ rest columns patterns
    cases values with
    | nil => simp [row] at matched
    | cons v vs =>
    obtain ⟨c, cs', same, valueHead, valueRest⟩ := valuesFit_cons types v vs _ valued
    cases same
    simp only [row, one, Bool.true_and] at matched
    simp only [bind_pure, pure_bind, bind_ok] at h
    obtain ⟨seen, hseen, siblings, hsiblings, h⟩ := h
    -- every case of the type was tried
    have from_tried : length siblings > 0 → tryEach rows rest siblings 0 = some (Except.ok none) →
        any rows (v :: vs) = true := by
      intro some_siblings tried
      have listing : «claims».«lists» siblings (casesAt types column) = some (.ok true) := by
        rcases siblings_fit types column cs rows fit siblings hsiblings with empty | listing
        · subst empty; simp [Trellis.length] at some_siblings
        · exact listing
      cases v with
      | «AnyShape» =>
        rw [«claims».«valueFits».eq_def] at valueHead
        simp only [bind_pure, pure_ok] at valueHead
        have no_cases : casesAt types column = [] := by
          cases h : casesAt types column with
          | nil => rfl
          | cons _ _ => rw [h] at valueHead; simp [Trellis.length, pure_ok] at valueHead; omega
        rw [no_cases, «claims».«lists».eq_def] at listing
        cases siblings with
        | nil => simp [Trellis.length] at some_siblings
        | cons _ _ => simp [pure_ok] at listing
      | «CaseShape» name vargs vsibs =>
        rw [«claims».«valueFits».eq_def] at valueHead
        simp only [bind_pure] at valueHead
        obtain ⟨k, found_k, vargsFit⟩ := valueArgs types name vargs _ valueHead
        obtain ⟨i, s, at_i, named, arity⟩ := listed name k _ siblings listing found_k
        obtain ⟨narrowed, hnarrow, covered⟩ :=
          triedIH rows rest siblings 0 tried i (by simp) s at_i k.«takes».length arity
        have arity_is := (valuesFit_append types vs cs valueRest vargs _ vargsFit).2
        have wild : row (List.replicate k.«takes».length .«AnyShape») vargs = true := by
          have := row_wildcards vargs [] []
          simpa [arity_is, row] using this
        exact through_case rows narrowed name (List.replicate k.«takes».length .«AnyShape») rest types
          column cs k vargs vs vsibs found_k fit (by simp) vargsFit valueRest
          (by rw [named, arity] at hnarrow; simpa [Trellis.length] using hnarrow)
          (patternsFit_append types rest cs restFits _ _ (wildcards_fit types k.«takes»)) wild matched covered
    -- only the rows that begin `_` were looked at
    have from_defaults : ∀ defaults, «exhaust».«defaultRows» rows = some (.ok defaults) →
        useful defaults rest = some (Except.ok none) → any rows (v :: vs) = true := by
      intro defaults hdefaults hfound
      have rest_of := default_rows types column cs vs v rows fit defaults hdefaults
      exact rest_of.2 (usefulIH _ _ hfound types cs vs rest_of.1 restFits valueRest matched)
    split at h
    all_goals (try simp only [bind_pure, pure_bind] at h)
    all_goals (try split at h)
    all_goals first
      | contradiction
      | exact from_tried (of_decide_eq_true ‹decide (length siblings > 0) = true›) h
      | (simp only [bind_ok] at h
         obtain ⟨defaults, hdefaults, found, hfound, h⟩ := h
         cases found with
         | none => exact from_defaults defaults hdefaults hfound
         | some values =>
           simp only [bind_ok, pure_ok] at h
           obtain ⟨_, _, h⟩ := h
           cases h)

theorem Proof.«claims».«noCaseMissed».holds : Claim.«claims».«noCaseMissed».holds := by
  intro types columns rows vector values h
  rw [«claims».«noCaseMissed».eq_def] at h
  simp only [bind_pure, pure_bind, bind_ok] at h
  -- each thing assumed of the input holds, or the claim is `true`
  obtain ⟨fit, hfit, h⟩ := h
  cases fit with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok] at h
  obtain ⟨patterns, hpatterns, h⟩ := h
  cases patterns with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok] at h
  obtain ⟨valued, hvalued, h⟩ := h
  cases valued with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok] at h
  obtain ⟨matched, hmatched, h⟩ := h
  rw [row_is, pure_ok] at hmatched
  cases matched with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok] at h
  obtain ⟨found, hfound, h⟩ := h
  cases found with
  | some _ => simp [pure_ok] at h
  | none =>
    have all := useful_covers rows vector hfound types columns values
      (rowsFit_is types columns rows hfit) hpatterns hvalued hmatched
    simp only [bind_pure] at h
    rw [any_is, all, pure_ok] at h
    cases h

/-! ## What `useful` reports is missed

The other way round: a row of the answer stands for values that `vector` matches and no row does. -/

def Distinct (types : Types) : Prop := ∀ column, ((casesAt types column).map (·.«name»)).Nodup

def Missed (rows : List (List Shape)) (vector result : List Shape) : Prop :=
  result.length = vector.length ∧
    ∀ instance', row result instance' = true → row vector instance' = true ∧ any rows instance' = false

theorem row_length : ∀ ps vs : List Shape, row ps vs = true → ps.length = vs.length
  | [], vs, h => by cases vs <;> simp_all [row]
  | p :: ps, [], h => by simp [row] at h
  | p :: ps, v :: vs, h => by
    simp only [row, Bool.and_eq_true] at h
    simp [row_length ps vs h.2]

theorem siblings_irrelevant (rows : List (List Shape)) (name : Text) (args vs : List Shape) (s t : List Sib) :
    any rows (.«CaseShape» name args s :: vs) = any rows (.«CaseShape» name args t :: vs) := by
  have alike : ∀ p : Shape, one p (.«CaseShape» name args s) = one p (.«CaseShape» name args t) := by
    intro p; cases p <;> simp [one]
  have rows_alike : ∀ r : List Shape,
      row r (.«CaseShape» name args s :: vs) = row r (.«CaseShape» name args t :: vs) := by
    intro r; cases r <;> simp [row, alike]
  simp [any, rows_alike]

theorem take_is (values : List Shape) (count : Int) : ∀ (n : Nat) (at' : Int), 0 ≤ at' → (count - at').toNat = n →
    ∀ t, «exhaust».«take» values at' count = some (.ok t) → t = (values.drop at'.toNat).take n := by
  intro n
  induction n with
  | zero =>
    intro at' _ left t h
    have done : at' ≥ count := by omega
    rw [«exhaust».«take».eq_def] at h
    simp [done, pure_ok] at h
    simp [h]
  | succ n ih =>
    intro at' low left t h
    have more : ¬ at' ≥ count := by omega
    rw [«exhaust».«take».eq_def] at h
    simp only [more, decide_false, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok, pure_ok] at h
    obtain ⟨first, hfirst, next, hnext, others, hothers, h⟩ := h
    have nn : ¬ at' < 0 := by omega
    unfold Trellis.index at hfirst
    simp only [nn, ite_false] at hfirst
    split at hfirst
    · rename_i value same
      simp [pure_ok] at hfirst
      subst hfirst
      simp only [Trellis.add, checked_eq_ok] at hnext
      have rest_of := ih next (by omega) (by omega) others hothers
      have inside : at'.toNat < values.length := by
        rcases Nat.lt_or_ge at'.toNat values.length with less | ge
        · exact less
        · rw [List.getElem?_eq_none ge] at same; cases same
      have step : next.toNat = at'.toNat + 1 := by omega
      rw [List.drop_eq_getElem_cons inside, List.take_succ_cons, ← h, rest_of, step]
      rw [List.getElem?_eq_getElem inside] at same
      cases same
      rfl
    · cases hfirst

theorem drop_is (values : List Shape) : ∀ (n : Nat) (count : Int), 0 ≤ count → values.length - count.toNat = n →
    ∀ d, «exhaust».«drop» values count = some (.ok d) → d = values.drop count.toNat := by
  intro n
  induction n with
  | zero =>
    intro count low left d h
    have done : count ≥ Trellis.length values := by
      simp only [Trellis.length, Int.ofNat_eq_natCast]; omega
    rw [«exhaust».«drop».eq_def] at h
    simp [done, pure_ok] at h
    rw [h, List.drop_eq_nil_of_le (by omega)]
  | succ n ih =>
    intro count low left d h
    have inside : count.toNat < values.length := by omega
    have more : ¬ count ≥ Trellis.length values := by
      simp only [Trellis.length, Int.ofNat_eq_natCast]; omega
    rw [«exhaust».«drop».eq_def] at h
    simp only [more, decide_false, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok, pure_ok] at h
    obtain ⟨first, hfirst, next, hnext, others, hothers, h⟩ := h
    have nn : ¬ count < 0 := by omega
    unfold Trellis.index at hfirst
    simp only [nn, ite_false, List.getElem?_eq_getElem inside, pure_ok] at hfirst
    simp only [Trellis.add, checked_eq_ok] at hnext
    have step : next.toNat = count.toNat + 1 := by omega
    have rest_of := ih next (by omega) (by omega) others hothers
    rw [List.drop_eq_getElem_cons inside, ← h, rest_of, step, hfirst]
    rfl

theorem rebuild_some (values result : List Shape) (name : Text) (n : Nat) (sibs : List Sib)
    (h : «exhaust».«rebuild» (some values) name (Int.ofNat n) sibs = some (.ok (some result))) :
    result = .«CaseShape» name (values.take n) sibs :: values.drop n := by
  rw [«exhaust».«rebuild».eq_def] at h
  simp only [bind_pure, pure_bind, bind_ok, pure_ok] at h
  obtain ⟨front, hfront, back, hback, h⟩ := h
  have f := take_is values (Int.ofNat n) n 0 (by omega) (by simp) front hfront
  have b := drop_is values _ (Int.ofNat n) (by simp) rfl back hback
  simp at f b
  cases h
  rw [f, b]
  rfl

theorem rebuild_from (found : Option (List Shape)) (name : Text) (arity : Int) (sibs : List Sib)
    (result : List Shape) (h : «exhaust».«rebuild» found name arity sibs = some (.ok (some result))) :
    ∃ values, found = some values := by
  cases found with
  | some values => exact ⟨values, rfl⟩
  | none =>
    rw [«exhaust».«rebuild».eq_def] at h
    simp [pure_ok] at h

/-- The step both a case in `vector` and a case tried for `_` come to. -/
theorem missed_case (rows narrowed : List (List Shape)) (name : Text) (pre rest values : List Shape)
    (types : Types) (column : Int) (cs : List Int) (k : Case) (sibs : List Sib)
    (found : find (casesAt types column) name = some k)
    (fit : Fit types rows (column :: cs))
    (arity : pre.length = k.«takes».length)
    (special : «exhaust».«specialise» rows name (Int.ofNat pre.length) = some (.ok narrowed))
    (missed : Missed narrowed (pre ++ rest) values)
    (instance' : List Shape)
    (matched : row (.«CaseShape» name (values.take pre.length) sibs :: values.drop pre.length) instance' = true) :
    ∃ inside s others, instance' = .«CaseShape» name inside s :: others ∧
      row pre inside = true ∧ row rest others = true ∧ any rows instance' = false := by
  cases instance' with
  | nil => simp [row] at matched
  | cons v others =>
    simp only [row, Bool.and_eq_true] at matched
    cases v with
    | «AnyShape» => simp [one] at matched
    | «CaseShape» other inside s =>
      simp only [one, Bool.and_eq_true] at matched
      have same : name = other := by simpa using matched.1.1
      subst same
      have long : pre.length ≤ values.length := by
        rw [missed.1, List.length_append]; omega
      have front_length : (values.take pre.length).length = pre.length := by
        rw [List.length_take]; omega
      have inside_length : inside.length = pre.length := by
        rw [← row_length _ _ matched.1.2, front_length]
      have whole : row values (inside ++ others) = true := by
        have split := row_append (values.take pre.length) inside (values.drop pre.length) others
          (by rw [front_length, inside_length])
        rw [List.take_append_drop] at split
        rw [split, matched.1.2, matched.2]; rfl
      have both := missed.2 (inside ++ others) whole
      have parts := both.1
      rw [row_append pre inside rest others inside_length.symm, Bool.and_eq_true] at parts
      have narrow := specialise_fit types name k column cs pre.length arity found rows fit narrowed special
      have kept := specialise_keeps name inside others rows
        (by simpa [Trellis.length, inside_length] using narrow.2)
        narrowed (by simpa [Trellis.length, inside_length] using special)
      refine ⟨inside, s, others, rfl, parts.1, parts.2, ?_⟩
      rw [siblings_irrelevant rows name inside others s [], ← kept]
      exact both.2

theorem nodup_le {α : Type} [BEq α] [LawfulBEq α] : ∀ (l m : List α), l.Nodup → (∀ a ∈ l, a ∈ m) → l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intro m _ _; simp
  | cons a l ih =>
    intro m nodup sub
    rw [List.nodup_cons] at nodup
    have here : a ∈ m := sub a List.mem_cons_self
    have rest : ∀ b ∈ l, b ∈ m.erase a := by
      intro b member
      have differ : b ≠ a := fun same => nodup.1 (same ▸ member)
      exact (List.mem_erase_of_ne differ).2 (sub b (List.mem_cons_of_mem _ member))
    have := ih (m.erase a) nodup.2 rest
    rw [List.length_erase_of_mem here] at this
    have : 0 < m.length := List.length_pos_of_mem here
    simp only [List.length_cons]; omega

/-! The names at the heads of the rows, as the map the compiler builds. -/

theorem place_keys (key : Text) (value : Bool) : ∀ (entries : List (Text × Bool)) (k : Text),
    k ∈ (Map.place key value entries).map Prod.fst ↔ k = key ∨ k ∈ entries.map Prod.fst := by
  intro entries
  induction entries with
  | nil => intro k; simp [Map.place]
  | cons entry rest ih =>
    intro k
    obtain ⟨a, v⟩ := entry
    unfold Map.place
    by_cases same : key = a
    · simp [same]
    · by_cases before : key < a
      · simp [same, before]
      · simp only [same, before, ite_false, List.map_cons, List.mem_cons, ih]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

theorem place_nodup (key : Text) (value : Bool) : ∀ entries : List (Text × Bool),
    entries.Pairwise (fun a b => a.1 < b.1) →
    (Map.place key value entries).Pairwise (fun a b => a.1 < b.1) := by
  intro entries
  induction entries with
  | nil => intro _; simp [Map.place]
  | cons entry rest ih =>
    intro sorted
    obtain ⟨a, v⟩ := entry
    rw [List.pairwise_cons] at sorted
    unfold Map.place
    by_cases same : key = a
    · simp only [same, ite_true, List.pairwise_cons]
      exact sorted
    · by_cases before : key < a
      · simp only [same, before, ite_false, ite_true]
        refine List.pairwise_cons.2 ⟨fun e member => ?_, List.pairwise_cons.2 sorted⟩
        cases member with
        | head => exact before
        | tail _ later => exact List.lt_trans before (sorted.1 e later)
      · simp only [same, before, ite_false]
        refine List.pairwise_cons.2 ⟨fun e member => ?_, ih sorted.2⟩
        have after : a < key := by
          rcases List.le_iff_lt_or_eq.1 (List.not_lt.1 before) with less | equal
          · exact less
          · exact absurd equal.symm same
        have key_of : e.1 ∈ (Map.place key value rest).map Prod.fst := List.mem_map.2 ⟨e, member, rfl⟩
        rcases (place_keys key value rest e.1).1 key_of with is_key | old
        · rw [is_key]; exact after
        · obtain ⟨f, fm, fk⟩ := List.mem_map.1 old
          rw [← fk]; exact sorted.1 f fm

def headName : List Shape → Option Text
  | .«CaseShape» name _ _ :: _ => some name
  | _ => none

def note (found : Map Text Bool) (r : List Shape) : Map Text Bool :=
  match headName r with
  | some name => found.set name true
  | none => found

theorem noteHead_is (found : Map Text Bool) (r : List Shape) :
    «exhaust».«noteHead» found r = pure (note found r) := by
  unfold «exhaust».«noteHead»
  cases r with
  | nil => simp [note, headName]
  | cons head tail => cases head <;> simp [note, headName]

theorem note_facts : ∀ (rows : List (List Shape)) (start : Map Text Bool),
    start.entries.Pairwise (fun a b => a.1 < b.1) →
    (rows.foldl note start).entries.Pairwise (fun a b => a.1 < b.1) ∧
    ∀ k, k ∈ (rows.foldl note start).keys ↔ k ∈ start.keys ∨ ∃ r ∈ rows, headName r = some k := by
  intro rows
  induction rows with
  | nil => intro start sorted; exact ⟨sorted, fun k => by simp⟩
  | cons first others ih =>
    intro start sorted
    have sorted' : (note start first).entries.Pairwise (fun a b => a.1 < b.1) := by
      unfold note
      cases headName first with
      | none => exact sorted
      | some name => exact place_nodup name true _ sorted
    have keys' : ∀ k, k ∈ (note start first).keys ↔ k ∈ start.keys ∨ headName first = some k := by
      intro k
      unfold note
      cases headName first with
      | none => simp
      | some name =>
        have := place_keys name true start.entries k
        simp only [Map.keys, Map.set, this, Option.some.injEq]
        constructor
        · rintro (h | h)
          · exact Or.inr h.symm
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl h.symm
    have later := ih (note start first) sorted'
    refine ⟨later.1, fun k => ?_⟩
    rw [List.foldl_cons, later.2 k, keys' k]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem fold_note (rows : List (List Shape)) (start seen : Map Text Bool)
    (h : Trellis.fold (m := M) rows start (fun found r => do pure (← «exhaust».«noteHead» found r)) = some (.ok seen)) :
    seen = rows.foldl note start := by
  have step : (fun (found : Map Text Bool) (r : List Shape) => do pure (← «exhaust».«noteHead» found r)) =
      fun found r => (pure (note found r) : M (Map Text Bool)) := by
    funext found r; simp [noteHead_is]
  rw [step] at h
  have all : ∀ (rows : List (List Shape)) (start : Map Text Bool),
      Trellis.fold (m := M) rows start (fun found r => pure (note found r)) = pure (rows.foldl note start) := by
    intro rows
    induction rows with
    | nil => intro start; simp [Trellis.fold]
    | cons first others ih => intro start; simpa [Trellis.fold] using ih (note start first)
  rw [all, pure_ok] at h
  exact h.symm

theorem get_none_iff (m : Map Text Bool) (k : Text) : m.get k = none ↔ k ∉ m.keys := by
  show Map.lookup k m.entries = none ↔ k ∉ m.entries.map Prod.fst
  induction m.entries with
  | nil => simp [Map.lookup]
  | cons entry rest ih =>
    obtain ⟨a, v⟩ := entry
    by_cases same : k = a
    · simp [Map.lookup, same]
    · simp [Map.lookup, same, ih]

theorem firstMissing_is (seen : Map Text Bool) (sibs : List Sib) : ∀ (rest : List Sib) (shape : Shape),
    «exhaust».«firstMissing» seen rest sibs = some (.ok shape) →
      (∃ one ∈ rest, seen.get one.«name» = none ∧ ∃ args, shape = .«CaseShape» one.«name» args sibs) ∨
      (∀ one ∈ rest, one.«name» ∈ seen.keys) := by
  intro rest
  induction rest with
  | nil => intro shape _; exact Or.inr (fun _ m => by cases m)
  | cons first others ih =>
    intro shape h
    rw [«exhaust».«firstMissing».eq_def] at h
    simp only [bind_pure, pure_bind] at h
    cases looked : seen.get first.«name» with
    | none =>
      simp only [looked, bind_ok, pure_ok] at h
      obtain ⟨args, _, h⟩ := h
      exact Or.inl ⟨first, List.mem_cons_self, looked, args, h.symm⟩
    | some b =>
      simp only [looked, bind_pure] at h
      rcases ih shape h with ⟨one', member, none', args, same⟩ | all
      · exact Or.inl ⟨one', List.mem_cons_of_mem _ member, none', args, same⟩
      · refine Or.inr (fun one' member => ?_)
        cases member with
        | head =>
          rcases Classical.em (first.«name» ∈ seen.keys) with there | gone
          · exact there
          · rw [(get_none_iff _ _).2 gone] at looked; cases looked
        | tail _ later => exact all one' later

theorem lists_is : ∀ (cases : List Case) (sibs : List Sib),
    «claims».«lists» sibs cases = some (.ok true) →
    sibs.map (·.«name») = cases.map (·.«name») ∧
    ∀ (i : Nat) (s : Sib), sibs[i]? = some s → ∃ k : Case, cases[i]? = some k ∧ s.«name» = k.«name» ∧
      s.«arity» = Int.ofNat k.«takes».length := by
  intro cases
  induction cases with
  | nil =>
    intro sibs h
    rw [«claims».«lists».eq_def] at h
    cases sibs with
    | nil => exact ⟨rfl, fun i s at_i => by simp at at_i⟩
    | cons _ _ => simp [pure_ok] at h
  | cons first rest ih =>
    intro sibs h
    rw [«claims».«lists».eq_def] at h
    cases sibs with
    | nil => simp [pure_ok] at h
    | cons sibling more =>
      simp only [bind_pure, pure_bind] at h
      cases names : sibling.«name» == first.«name»
      · simp [names, pure_ok] at h
      · simp only [names, ite_true, bind_pure, pure_bind] at h
        cases arities : sibling.«arity» == Trellis.length first.«takes»
        · simp [arities, pure_ok] at h
        · simp only [arities, ite_true, bind_pure, pure_bind] at h
          have later := ih more h
          have n1 : sibling.«name» = first.«name» := by simpa using names
          refine ⟨by simp [n1, later.1], fun i s at_i => ?_⟩
          cases i with
          | zero =>
            simp at at_i
            subst at_i
            exact ⟨first, rfl, n1, by simpa [Trellis.length] using arities⟩
          | succ i => exact later.2 i s (by simpa using at_i)

theorem find_at : ∀ (cases : List Case), (cases.map (·.«name»)).Nodup → ∀ (i : Nat) (k : Case),
    cases[i]? = some k → find cases k.«name» = some k := by
  intro cases
  induction cases with
  | nil => intro _ i k h; simp at h
  | cons first rest ih =>
    intro nodup i k h
    rw [List.map_cons, List.nodup_cons] at nodup
    cases i with
    | zero => simp at h; subst h; simp [find]
    | succ i =>
      have at_i : rest[i]? = some k := by simpa using h
      have member : k ∈ rest := List.mem_of_getElem? at_i
      have differ : (first.«name» == k.«name») = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun same => nodup.1 (List.mem_map.2 ⟨k, member, same.symm⟩)
      have := ih nodup.2 i k at_i
      simpa only [find, List.find?_cons, differ] using this

theorem default_member (r : List Shape) : ∀ rows defaults,
    «exhaust».«defaultRows» rows = some (.ok defaults) → (.«AnyShape» :: r) ∈ rows → r ∈ defaults := by
  intro rows
  induction rows with
  | nil => intro _ _ member; cases member
  | cons first others ih =>
    intro defaults h member
    rw [«exhaust».«defaultRows».eq_def] at h
    cases first with
    | nil =>
      simp only [bind_pure, pure_bind] at h
      cases member with
      | tail _ later => exact ih defaults h later
    | cons head tail =>
      cases head with
      | «AnyShape» =>
        simp only [bind_pure, pure_bind, bind_ok, pure_ok] at h
        obtain ⟨more, hmore, h⟩ := h
        subst h
        cases member with
        | head => exact List.mem_cons_self
        | tail _ later => exact List.mem_cons_of_mem _ (ih more hmore later)
      | «CaseShape» name args sibs =>
        simp only [bind_pure, pure_bind] at h
        cases member with
        | tail _ later => exact ih defaults h later

theorem some_siblings (types : Types) (column : Int) (cs : List Int) (name : Text) (args tail : List Shape)
    (found : List Sib) : ∀ rows, Fit types rows (column :: cs) → (.«CaseShape» name args found :: tail) ∈ rows →
    ∀ sibs, «exhaust».«siblingsOf» rows = some (.ok sibs) → sibs ≠ [] := by
  intro rows
  induction rows with
  | nil => intro _ member; cases member
  | cons first others ih =>
    intro fit member sibs h
    have fitFirst := fit first List.mem_cons_self
    have fitOthers : Fit types others (column :: cs) := fun r m => fit r (List.mem_cons_of_mem _ m)
    cases first with
    | nil => have := patternsFit_length types [] _ fitFirst; simp at this
    | cons head rest =>
      obtain ⟨c, cs', same, headFits, _⟩ := patternsFit_cons types head rest _ fitFirst
      cases same
      rw [«exhaust».«siblingsOf».eq_def] at h
      cases head with
      | «AnyShape» =>
        simp only [bind_pure, pure_bind] at h
        cases member with
        | tail _ later => exact ih fitOthers later sibs h
      | «CaseShape» other inside has =>
        simp only [bind_pure, pure_bind, pure_ok] at h
        subst h
        intro empty
        subst empty
        obtain ⟨listing, k, found_k, _⟩ := caseFit types other inside [] _ headFits
        have names := (lists_is _ _ listing).1
        cases there : casesAt types column with
        | nil => rw [there] at found_k; simp [find] at found_k
        | cons _ _ => rw [there] at names; simp at names

open Lean.Order in
theorem admissible_some {α β : Type} (Q : α → β → List Shape → Prop) :
    admissible (fun f : α → β → M (Option (List Shape)) =>
      ∀ a b r, f a b = some (Except.ok (some r)) → Q a b r) :=
  admissible_pi_apply (fun a (g : β → M (Option (List Shape))) => ∀ b r, g b = some (Except.ok (some r)) → Q a b r) (fun a =>
    admissible_pi_apply (fun b (x : M (Option (List Shape))) => ∀ r, x = some (Except.ok (some r)) → Q a b r) (fun b =>
      admissible_pi _ (fun r => Option.admissible_eq_some (Q a b r) (Except.ok (some r)))))

open Lean.Order in
theorem admissible_some_of_four {α β γ δ : Type} (Q : α → β → γ → δ → List Shape → Prop) :
    admissible (fun f : α → β → γ → δ → M (Option (List Shape)) =>
      ∀ a b c d r, f a b c d = some (Except.ok (some r)) → Q a b c d r) :=
  admissible_pi_apply (fun a (g : β → γ → δ → M (Option (List Shape))) => ∀ b c d r, g b c d = some (Except.ok (some r)) → Q a b c d r) (fun a =>
    admissible_pi_apply (fun b (g : γ → δ → M (Option (List Shape))) => ∀ c d r, g c d = some (Except.ok (some r)) → Q a b c d r) (fun b =>
      admissible_pi_apply (fun c (g : δ → M (Option (List Shape))) => ∀ d r, g d = some (Except.ok (some r)) → Q a b c d r) (fun c =>
        admissible_pi_apply (fun d (x : M (Option (List Shape))) => ∀ r, x = some (Except.ok (some r)) → Q a b c d r) (fun d =>
          admissible_pi _ (fun r => Option.admissible_eq_some (Q a b c d r) (Except.ok (some r)))))))

def Reports (rows : List (List Shape)) (vector result : List Shape) : Prop :=
  ∀ (types : Types) (columns : List Int), Distinct types → Fit types rows columns →
    «claims».«patternsFit» types vector columns = some (.ok true) → Missed rows vector result

theorem useful_reports : ∀ rows vector result,
    «exhaust».«useful» rows vector = some (.ok (some result)) → Reports rows vector result := by
  refine «exhaust».«useful».fixpoint_induct
    (motive_1 := fun tryEach => ∀ rows rest siblings at' result, tryEach rows rest siblings at' = some (.ok (some result)) →
      ∀ (types : Types) (column : Int) (cs : List Int), Distinct types → Fit types rows (column :: cs) →
        «claims».«patternsFit» types rest cs = some (.ok true) →
        «claims».«lists» siblings (casesAt types column) = some (.ok true) →
        Missed rows (.«AnyShape» :: rest) result)
    (motive_2 := fun useful => ∀ rows vector result, useful rows vector = some (.ok (some result)) →
      Reports rows vector result)
    (motive_3 := fun usefulAny => ∀ rows rest result, usefulAny rows rest = some (.ok (some result)) →
      Reports rows (.«AnyShape» :: rest) result)
    (admissible_some_of_four _) (admissible_some _) (admissible_some _) ?tried ?vector ?wildcard
  case tried =>
    intro tryEach useful triedIH usefulIH rows rest siblings at' result h types column cs distinct fit restFits listing
    cases done : decide (at' ≥ Trellis.length siblings) with
    | true => simp [done, pure_ok] at h
    | false =>
    simp only [done, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok] at h
    obtain ⟨one', hone, narrowed, hnarrow, wild, hwild, found, hfound, h⟩ := h
    have positive : 0 ≤ at' := by
      rcases Int.lt_or_le at' 0 with neg | ok
      · simp [Trellis.index, neg] at hone; cases hone
      · exact ok
    have this_one : siblings[at'.toNat]? = some one' := by
      have nn : ¬ at' < 0 := by omega
      unfold Trellis.index at hone
      simp only [nn, ite_false] at hone
      split at hone
      · rename_i value same; rw [same]; simp [pure_ok] at hone; rw [hone]
      · cases hone
    cases found with
    | none =>
      simp only [bind_pure, pure_bind, bind_ok] at h
      obtain ⟨next, _, h⟩ := h
      exact triedIH rows rest siblings next result h types column cs distinct fit restFits listing
    | some values =>
      simp only [bind_pure] at h
      obtain ⟨k, at_k, named, arity⟩ := (lists_is _ _ listing).2 _ _ this_one
      have found_k : find (casesAt types column) one'.«name» = some k := by
        rw [named]; exact find_at _ (distinct column) _ _ at_k
      rw [arity] at hwild hnarrow h
      have wild_is := anything_is k.«takes».length wild hwild
      subst wild_is
      have result_is := rebuild_some _ _ _ _ _ h
      have narrow := specialise_fit types one'.«name» k column cs k.«takes».length rfl found_k rows fit narrowed hnarrow
      have missed := usefulIH _ _ _ hfound types (k.«takes» ++ cs) distinct narrow.1
        (patternsFit_append types rest cs restFits _ _ (wildcards_fit types k.«takes»))
      subst result_is
      refine ⟨?_, fun instance' matched => ?_⟩
      · have := missed.1
        simp only [List.length_append, List.length_replicate] at this
        simp only [List.length_cons, List.length_drop]; omega
      · obtain ⟨inside, s, others, same, _, rest_matched, unmatched⟩ :=
          missed_case rows narrowed one'.«name» (List.replicate k.«takes».length .«AnyShape») rest values
            types column cs k siblings found_k fit (by simp) (by simpa using hnarrow) missed instance'
            (by simpa using matched)
        refine ⟨?_, unmatched⟩
        rw [same]; simp [row, one, rest_matched]
  case vector =>
    intro useful usefulAny usefulIH anyIH rows vector result h types columns distinct fit patterns
    cases vector with
    | nil =>
      simp only [bind_pure] at h
      rw [«exhaust».«emptyWhenNoRows».eq_def] at h
      cases rows with
      | cons first others =>
        have some_row : decide (Trellis.length (first :: others) > 0) = true := by
          apply decide_eq_true
          simp only [Trellis.length, Int.ofNat_eq_natCast, List.length_cons]; omega
        simp [some_row, pure_ok] at h
      | nil =>
        simp [Trellis.length, pure_ok] at h
        subst h
        exact ⟨rfl, fun instance' matched => ⟨matched, by simp [any]⟩⟩
    | cons head rest =>
      obtain ⟨column, cs, rfl, headFits, restFits⟩ := patternsFit_cons types head rest columns patterns
      cases head with
      | «AnyShape» =>
        simp only [bind_pure] at h
        exact anyIH rows rest result h types (column :: cs) distinct fit patterns
      | «CaseShape» name args sibs =>
        simp only [bind_pure, pure_bind, bind_ok] at h
        obtain ⟨narrowed, hnarrow, found, hfound, h⟩ := h
        obtain ⟨values, rfl⟩ := rebuild_from _ _ _ _ _ h
        have result_is := rebuild_some values result name args.length sibs h
        obtain ⟨_, k, found_k, argsFit_k⟩ := caseFit types name args sibs _ headFits
        have arity := patternsFit_length types args _ argsFit_k
        have narrow := specialise_fit types name k column cs args.length arity found_k rows fit narrowed hnarrow
        have missed := usefulIH _ _ _ hfound types (k.«takes» ++ cs) distinct narrow.1
          (patternsFit_append types rest cs restFits args _ argsFit_k)
        subst result_is
        refine ⟨?_, fun instance' matched => ?_⟩
        · have := missed.1
          simp only [List.length_append] at this
          simp only [List.length_cons, List.length_drop]; omega
        · obtain ⟨inside, s, others, same, args_matched, rest_matched, unmatched⟩ :=
            missed_case rows narrowed name args rest values types column cs k sibs found_k fit arity
              hnarrow missed instance' matched
          refine ⟨?_, unmatched⟩
          rw [same]; simp [row, one, args_matched, rest_matched]
  case wildcard =>
    intro tryEach useful triedIH usefulIH rows rest result h types columns distinct fit patterns
    obtain ⟨column, cs, rfl, _, restFits⟩ := patternsFit_cons types _ rest columns patterns
    simp only [bind_pure, pure_bind, bind_ok] at h
    obtain ⟨seen, hseen, siblings, hsiblings, h⟩ := h
    have seen_is := fold_note rows _ _ hseen
    have facts := note_facts rows Map.empty List.Pairwise.nil
    rw [← seen_is] at facts
    have in_seen : ∀ k, k ∈ seen.keys ↔ ∃ r ∈ rows, headName r = some k := by
      intro k; rw [facts.2 k]; simp [Map.keys, Map.empty]
    have from_tried : length siblings > 0 → tryEach rows rest siblings 0 = some (Except.ok (some result)) →
        Missed rows (.«AnyShape» :: rest) result := by
      intro nonempty tried
      have listing : «claims».«lists» siblings (casesAt types column) = some (.ok true) := by
        rcases siblings_fit types column cs rows fit siblings hsiblings with empty | listing
        · subst empty; simp [Trellis.length] at nonempty
        · exact listing
      exact triedIH rows rest siblings 0 result tried types column cs distinct fit restFits listing
    -- only the rows that begin `_` were looked at, so no case of the rest may be reached
    have from_defaults : ¬ (length siblings > 0 ∧ length seen.keys = length siblings) →
        ∀ defaults, «exhaust».«defaultRows» rows = some (.ok defaults) →
        ∀ values, useful defaults rest = some (Except.ok (some values)) →
        ∀ shape, «exhaust».«missing» seen siblings = some (.ok shape) →
        Missed rows (.«AnyShape» :: rest) (shape :: values) := by
      intro untried defaults hdefaults values hfound shape hshape
      have rest_of := default_rows types column cs [] .«AnyShape» rows fit defaults hdefaults
      have missed := usefulIH _ _ _ hfound types cs distinct rest_of.1 restFits
      refine ⟨by simp [missed.1], fun instance' matched => ?_⟩
      cases instance' with
      | nil => simp [row] at matched
      | cons v others =>
        simp only [row, Bool.and_eq_true] at matched
        have later := missed.2 others matched.2
        refine ⟨by simp [row, one, later.1], ?_⟩
        cases found : any rows (v :: others) with
        | false => rfl
        | true =>
          exfalso
          simp only [any, List.any_eq_true] at found
          obtain ⟨r, member, matches'⟩ := found
          have fits := fit r member
          cases r with
          | nil => have := patternsFit_length types [] _ fits; simp at this
          | cons p tail =>
            simp only [row, Bool.and_eq_true] at matches'
            cases p with
            | «AnyShape» =>
              have there := default_member tail rows defaults hdefaults member
              have : any defaults others = true := by
                simp only [any, List.any_eq_true]; exact ⟨tail, there, matches'.2⟩
              rw [later.2] at this; cases this
            | «CaseShape» name args has =>
              obtain ⟨c, cs', same, headFits, _⟩ := patternsFit_cons types _ tail _ fits
              cases same
              have nonempty := some_siblings types column cs name args tail has rows fit member siblings hsiblings
              have positive : length siblings > 0 := by
                cases siblings with
                | nil => exact absurd rfl nonempty
                | cons _ _ => simp only [Trellis.length, Int.ofNat_eq_natCast, List.length_cons]; omega
              have listing : «claims».«lists» siblings (casesAt types column) = some (.ok true) := by
                rcases siblings_fit types column cs rows fit siblings hsiblings with empty | listing
                · exact absurd empty nonempty
                · exact listing
              have named_in : name ∈ seen.keys := (in_seen name).2 ⟨_, member, rfl⟩
              have first : «exhaust».«firstMissing» seen siblings siblings = some (.ok shape) := by
                rw [«exhaust».«missing».eq_def] at hshape
                cases siblings with
                | nil => exact absurd rfl nonempty
                | cons _ _ => simpa only [bind_pure] using hshape
              rcases firstMissing_is seen siblings siblings shape first with ⟨one', _, unseen, inside, shape_is⟩ | all
              · -- the value is of a case no row names, and this row names one
                subst shape_is
                cases v with
                | «AnyShape» => simp [one] at matched
                | «CaseShape» other vargs vsibs =>
                  simp only [one, Bool.and_eq_true] at matched matches'
                  have a : one'.«name» = other := by simpa using matched.1.1
                  have b : name = other := by simpa using matches'.1.1
                  exact (get_none_iff _ _).1 unseen (by rw [a, ← b]; exact named_in)
              · -- every case is named by some row, so they would all have been tried
                apply untried
                refine ⟨positive, ?_⟩
                have names := (lists_is _ _ listing).1
                have nodup : (siblings.map (·.«name»)).Nodup := by rw [names]; exact distinct column
                have keys_nodup : seen.keys.Nodup :=
                  List.Pairwise.map Prod.fst (fun a b less => fun same => List.lt_irrefl _ (same ▸ less)) facts.1
                have one_way : siblings.length ≤ seen.keys.length := by
                  have := nodup_le _ seen.keys nodup (fun n member => by
                    obtain ⟨s, sm, rfl⟩ := List.mem_map.1 member
                    exact all s sm)
                  simpa using this
                have other_way : seen.keys.length ≤ siblings.length := by
                  have := nodup_le seen.keys (siblings.map (·.«name»)) keys_nodup (fun n member => by
                    obtain ⟨r', rm, head⟩ := (in_seen n).1 member
                    have fits' := fit r' rm
                    cases r' with
                    | nil => simp [headName] at head
                    | cons p' tail' =>
                      cases p' with
                      | «AnyShape» => simp [headName] at head
                      | «CaseShape» name' args' has' =>
                        simp only [headName, Option.some.injEq] at head
                        subst head
                        obtain ⟨c, cs', same, headFits', _⟩ := patternsFit_cons types _ tail' _ fits'
                        cases same
                        obtain ⟨_, k, found_k, _⟩ := caseFit types name' args' has' _ headFits'
                        rw [names]
                        have := List.find?_some found_k
                        exact List.mem_map.2 ⟨k, List.mem_of_find?_eq_some found_k, by simpa using this⟩)
                  simpa using this
                simp only [Trellis.length, Int.ofNat_eq_natCast]; omega
    split at h
    all_goals (try simp only [bind_pure, pure_bind] at h)
    all_goals (try split at h)
    all_goals first
      | contradiction
      | exact from_tried (of_decide_eq_true ‹decide (length siblings > 0) = true›) h
      | (simp only [bind_ok] at h
         obtain ⟨defaults, hdefaults, found, hfound, h⟩ := h
         cases found with
         | none => simp [pure_ok] at h
         | some values =>
           simp only [bind_pure, pure_bind, bind_ok, pure_ok] at h
           obtain ⟨shape, hshape, h⟩ := h
           cases h
           refine from_defaults (fun both => ?_) defaults hdefaults values hfound shape hshape
           have p : decide (length siblings > 0) = true := decide_eq_true both.1
           have q : (length seen.keys == length siblings) = true := by simp [both.2]
           first | contradiction | exact absurd p ‹¬decide (length siblings > 0) = true›)

theorem distinctIn_is : ∀ cases : List Case, «claims».«distinctIn» cases = some (.ok true) →
    (cases.map (·.«name»)).Nodup := by
  have named_is : ∀ (name : Text) (cases : List Case), «claims».«named» cases name = some (.ok false) →
      name ∉ cases.map (·.«name») := by
    intro name cases
    induction cases with
    | nil => intro _; simp
    | cons first rest ih =>
      intro h
      rw [«claims».«named».eq_def] at h
      simp only [bind_pure] at h
      cases same : first.«name» == name
      · simp only [same, Bool.false_eq_true, ite_false, bind_pure] at h
        have differ : name ≠ first.«name» := fun e => by simp [e] at same
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨differ, ih h⟩
      · simp [same, pure_ok] at h
  intro cases
  induction cases with
  | nil => intro _; simp
  | cons first rest ih =>
    intro h
    rw [«claims».«distinctIn».eq_def] at h
    simp only [bind_pure, pure_bind, bind_ok] at h
    obtain ⟨there, hthere, h⟩ := h
    cases there with
    | true => simp [pure_ok] at h
    | false =>
      simp only [Bool.not_false, ite_true, bind_pure] at h
      rw [List.map_cons, List.nodup_cons]
      exact ⟨named_is _ _ hthere, ih h⟩

theorem distinct_is : ∀ types : Types, «claims».«distinctNames» types = some (.ok true) → Distinct types := by
  have all : ∀ types : Types, «claims».«distinctNames» types = some (.ok true) →
      ∀ cases ∈ types, (cases.map (·.«name»)).Nodup := by
    intro types
    induction types with
    | nil => intro _ cases m; cases m
    | cons first others ih =>
      intro h cases member
      rw [«claims».«distinctNames».eq_def] at h
      simp only [bind_pure, pure_bind, bind_ok] at h
      obtain ⟨d, hd, h⟩ := h
      cases d with
      | false => simp [pure_ok] at h
      | true =>
        simp only [ite_true, bind_pure] at h
        cases member with
        | head => exact distinctIn_is _ hd
        | tail _ later => exact ih h cases later
  intro types h column
  unfold casesAt
  split
  · cases there : types[column.toNat]? with
    | none => simp
    | some cases => exact all types h cases (List.mem_of_getElem? there)
  · simp

theorem Proof.«claims».«reportedIsMissing».holds : Claim.«claims».«reportedIsMissing».holds := by
  intro types columns rows vector instance' h
  rw [«claims».«reportedIsMissing».eq_def] at h
  simp only [bind_pure, pure_bind, bind_ok] at h
  obtain ⟨distinct, hdistinct, h⟩ := h
  cases distinct with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok] at h
  obtain ⟨fit, hfit, h⟩ := h
  cases fit with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok] at h
  obtain ⟨patterns, hpatterns, h⟩ := h
  cases patterns with
  | false => simp [pure_ok] at h
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_ok] at h
  obtain ⟨found, hfound, h⟩ := h
  cases found with
  | none => simp [pure_ok] at h
  | some values =>
    have missed := useful_reports rows vector values hfound types columns (distinct_is types hdistinct)
      (rowsFit_is types columns rows hfit) hpatterns
    simp only [bind_pure, pure_bind, bind_ok, row_is, any_is, ok_bind] at h
    by_cases matched : row values instance' = true
    · have both := missed.2 instance' matched
      simp [matched, both.1, both.2, row_is, any_is, pure_ok, ok_bind] at h
    · simp [matched, row_is, pure_ok] at h
