import Model
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Trellis

/-!
Where `alwaysAnswers` holds of a body, no run of it leaves without having
called or kept `resume`.
-/

abbrev S := Unit × Unit
abbrev Er := Empty ⊕ Empty
abbrev H0 := «types».«Types».Ops S Er
abbrev Ans := «check».«Answer»
abbrev End := «claims».«End»
abbrev Run := «record at end» Int «claims».«End»
abbrev Ex := «typed».«TExpr»

def u : S := ((), ())

/-! ## Reading what a computation gave -/

theorem then_ok {ε α β : Type} {x : E S ε α} {f : α → E S ε β} {s t : S} {b : β}
    (h : (x >>= f) s = some (.ok b, t)) : ∃ a, x u = some (.ok a, u) ∧ f a u = some (.ok b, u) := by
  rw [bind_run] at h
  cases e : x s with
  | none => rw [e] at h; cases h
  | some q =>
    obtain ⟨r, w⟩ := q
    rw [e] at h
    cases r with
    | error _ => cases h
    | ok a => exact ⟨a, e, h⟩

theorem pure_okE {ε α : Type} {a b : α} {s t : S} (h : (pure a : E S ε α) s = some (.ok b, t)) : a = b := by
  cases h; rfl

theorem lifted_ok {ε α : Type} {x : M α} {a : α} {s t : S}
    (h : (liftM x : E S ε α) s = some (.ok a, t)) : x = some (.ok a) := by
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r => cases r <;> cases h <;> rfl

theorem index_mem {α : Type} {list : List α} {at' : Int} {v : α} (h : Trellis.index list at' = some (.ok v)) :
    v ∈ list := by
  unfold Trellis.index at h
  split at h
  · cases h
  · cases got : list[at'.toNat]? with
    | some w => rw [got] at h; cases h; exact List.mem_of_getElem? got
    | none => rw [got] at h; cases h

theorem index_drop {α : Type} {list : List α} {at' : Int} {v : α} (h : Trellis.index list at' = some (.ok v)) :
    list.drop at'.toNat = v :: list.drop (at'.toNat + 1) ∧ 0 ≤ at' := by
  unfold Trellis.index at h
  split at h
  · cases h
  · cases got : list[at'.toNat]? with
    | some w =>
      rw [got] at h; cases h
      obtain ⟨lt, is⟩ := List.getElem?_eq_some_iff.mp got
      exact ⟨by rw [List.drop_eq_getElem_cons lt, is], by omega⟩
    | none => rw [got] at h; cases h

theorem add_ok {a b v : Int} (h : Trellis.add a b = some (.ok v)) : v = a + b :=
  ((checked_eq_ok _ _).mp h).2.symm

theorem run_handled {α : Type} (body : E S Er α)
    (final : Empty → E S Empty α) (v : α)
    (h : run (handling (σ := Unit) (ε := Empty) (L := Unit) (A := Empty) () body final) = some (.ok v)) :
    ∃ t, body u = some (.ok v, t) := by
  rw [run_eq, handling_run] at h
  unfold u
  cases e : body ((), ()) with
  | none => rw [e] at h; cases h
  | some q =>
    obtain ⟨r, t⟩ := q
    rw [e] at h
    cases r with
    | ok a =>
      cases h
      exact ⟨t, rfl⟩
    | error why =>
      cases why with
      | stop why => cases h
      | raised what =>
        cases what with
        | inl x => exact nomatch x
        | inr x => exact nomatch x

theorem map_is {α β : Type} (g : α → β) (list : List α) :
    Trellis.map (m := M) list (fun x => pure (g x)) = pure (list.map g) := by
  unfold Trellis.map
  induction list with
  | nil => rfl
  | cons x rest ih => simp [List.mapM_cons, ih]

theorem map_lift {α β : Type} (g : α → β) (list : List α) :
    Trellis.map (m := E S Er) list (fun x => liftM (pure (g x) : M β)) = pure (list.map g) := by
  unfold Trellis.map
  induction list with
  | nil => rfl
  | cons x rest ih =>
    have one : (liftM (pure (g x) : M β) : E S Er β) = pure (g x) := rfl
    simp [List.mapM_cons, ih, one]

def fieldValue : «typed».«TFieldValue» → Ex
  | .«TFieldValue» _ v => v

def itemValue : «typed».«TItem» → Ex
  | .«TItem» _ v => v

theorem fieldExpr_is : «claims».«fieldExpr» = fun f => pure (fieldValue f) := by
  funext f; cases f; rfl

theorem itemExpr_is : «claims».«itemExpr» = fun f => pure (itemValue f) := by
  funext f; cases f; rfl

/-! ## What an answer says about a run -/

def Safe (e : End) : Prop := e ≠ .«Goes» false ∧ e ≠ .«Left» false

def Keeps (done : Bool) : End → Prop
  | .«Goes» f => f = done
  | .«Left» f => f = done
  | .«Stopped» => True

def Spec : Ans → Bool → End → Prop
  | .«Answered», _, e => Safe e
  | .«Pending», done, e => e = .«Stopped» ∨ e = .«Left» true ∨ ∃ f, e = .«Goes» f ∧ (done = true → f = true)
  | .«Missed», _, _ => True

def Good (done : Bool) (e : End) (quiet : M Bool) (answer : E S Er Ans) : Prop :=
  (quiet = some (.ok false) → Keeps done e) ∧ (done = true → Safe e) ∧
    ∀ a, answer u = some (.ok a, u) → Spec a done e

theorem safe_stopped : Safe .«Stopped» := by constructor <;> intro h <;> cases h
theorem safe_goes : Safe (.«Goes» true) := by constructor <;> intro h <;> cases h
theorem safe_left : Safe (.«Left» true) := by constructor <;> intro h <;> cases h

theorem spec_of_safe {a : Ans} {done : Bool} {e : End} (h : Safe e) : Spec a done e := by
  cases a
  · exact h
  · cases e with
    | «Goes» f =>
      cases f
      · exact absurd rfl h.1
      · exact .inr (.inr ⟨true, rfl, fun _ => rfl⟩)
    | «Left» f =>
      cases f
      · exact absurd rfl h.2
      · exact .inr (.inl rfl)
    | «Stopped» => exact .inl rfl
  · trivial

theorem spec_stopped (a : Ans) (done : Bool) : Spec a done .«Stopped» := spec_of_safe safe_stopped

theorem spec_still (done : Bool) : Spec .«Pending» done (.«Goes» done) := .inr (.inr ⟨done, rfl, id⟩)

theorem still_mono (done : Bool) (h : done = true) : Safe (.«Goes» done) := by subst h; exact safe_goes

/-- What follows a step: it runs only where the step goes on. -/
def follow (e1 e2 : End) : End :=
  match e1 with
  | .«Goes» _ => e2
  | _ => e1

def seqAns (a1 a2 : Ans) : Ans := if a1 = .«Pending» then a2 else a1

theorem seq_spec {done : Bool} {a1 a2 : Ans} {e1 e2 : End} (first : Spec a1 done e1)
    (mono : ∀ now, e1 = .«Goes» now → now = true → Safe e2)
    (later : ∀ now, e1 = .«Goes» now → a1 = .«Pending» → Spec a2 now e2) :
    Spec (seqAns a1 a2) done (follow e1 e2) := by
  cases a1
  · have : seqAns .«Answered» a2 = .«Answered» := rfl
    rw [this]
    cases e1 with
    | «Goes» now =>
      cases now
      · exact absurd rfl first.1
      · exact mono true rfl rfl
    | «Left» f => exact first
    | «Stopped» => exact first
  · have : seqAns .«Pending» a2 = a2 := rfl
    rw [this]
    rcases first with h | h | ⟨f, h, imp⟩
    · subst h; exact spec_stopped _ _
    · subst h; exact spec_of_safe safe_left
    · subst h
      have two := later f rfl rfl
      change Spec a2 done e2
      cases a2
      · exact two
      · rcases two with h | h | ⟨g, h, imp2⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨g, h, fun d => imp2 (imp d)⟩)
      · trivial
  · have : seqAns .«Missed» a2 = .«Missed» := rfl
    rw [this]; trivial

theorem seq_mono {done : Bool} {e1 e2 : End} (first : done = true → Safe e1)
    (later : ∀ now, e1 = .«Goes» now → now = true → Safe e2) : done = true → Safe (follow e1 e2) := by
  intro d
  have h := first d
  cases e1 with
  | «Goes» now =>
    cases now
    · exact absurd rfl h.1
    · exact later true rfl rfl
  | «Left» f => exact h
  | «Stopped» => exact h

theorem seq_keeps {done : Bool} {e1 e2 : End} (first : Keeps done e1)
    (later : ∀ now, e1 = .«Goes» now → Keeps now e2) : Keeps done (follow e1 e2) := by
  cases e1 with
  | «Goes» now =>
    have : now = done := first
    subst this
    exact later now rfl
  | «Left» f => exact first
  | «Stopped» => exact first

def bothAns (a b : Ans) : Ans :=
  if a = .«Missed» ∨ b = .«Missed» then .«Missed»
  else if a = .«Answered» ∧ b = .«Answered» then .«Answered» else .«Pending»

theorem next_is (a b : Ans) : «check».«next» a b = pure (seqAns a b) := by
  cases a <;> cases b <;> rfl

theorem together_is (a b : Ans) : «check».«together» a b = pure (bothAns a b) := by
  cases a <;> cases b <;> rfl

theorem both_left {a b : Ans} {done : Bool} {e : End} (h : Spec a done e) : Spec (bothAns a b) done e := by
  cases a <;> cases b <;> first | exact h | trivial | exact spec_of_safe h

theorem both_right {a b : Ans} {done : Bool} {e : End} (h : Spec b done e) : Spec (bothAns a b) done e := by
  cases a <;> cases b <;> first | exact h | trivial | exact spec_of_safe h

theorem seq_pending (a : Ans) : seqAns a .«Pending» = a := by cases a <;> rfl

/-! ## `resume` in the parts of a term that never resumes -/

theorem or_no {x y : M Bool}
    (h : (x >>= fun b => if b = true then pure true else y) = some (.ok false)) :
    x = some (.ok false) ∧ y = some (.ok false) := by
  obtain ⟨b, hx, rest⟩ := (bind_ok _ _ _).mp h
  cases b
  · exact ⟨hx, rest⟩
  · cases rest

theorem true_no {x : Bool} (h : (pure true : M Bool) = some (.ok false)) : False := by cases h

def quietNode (node : «typed».«TNode») : M Bool :=
  «check».«resumes» (.«TExpr» 0 (.«TVar» 0) none node)

theorem quiet_expr (l : Int) (k : «shapes».«Type») (c : Option «typed».«Coercion») (node : «typed».«TNode») :
    «check».«resumes» (.«TExpr» l k c node) = quietNode node := by
  unfold quietNode
  rw [«check».«resumes».eq_def, «check».«resumes».eq_def (.«TExpr» 0 _ _ _)]

theorem anyResumes_cons (x : Ex) (xs : List Ex) (h : «check».«anyResumes» (x :: xs) = some (.ok false)) :
    «check».«resumes» x = some (.ok false) ∧ «check».«anyResumes» xs = some (.ok false) := by
  rw [«check».«anyResumes».eq_def] at h
  simp only [bind_pure] at h
  exact or_no h

theorem valuesResume_is (fs : List «typed».«TFieldValue») (h : «check».«valuesResume» fs = some (.ok false)) :
    «check».«anyResumes» (fs.map fieldValue) = some (.ok false) := by
  induction fs with
  | nil => rw [«check».«anyResumes».eq_def]; rfl
  | cons f rest ih =>
    obtain ⟨name, v⟩ := f
    rw [«check».«valuesResume».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨a, b⟩ := or_no h
    rw [List.map_cons, «check».«anyResumes».eq_def]
    simp only [bind_pure, fieldValue, a, ok_bind]
    exact ih b

theorem itemsResume_is (is : List «typed».«TItem») (h : «check».«itemsResume» is = some (.ok false)) :
    «check».«anyResumes» (is.map itemValue) = some (.ok false) := by
  induction is with
  | nil => rw [«check».«anyResumes».eq_def]; rfl
  | cons f rest ih =>
    obtain ⟨sp, v⟩ := f
    rw [«check».«itemsResume».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨a, b⟩ := or_no h
    rw [List.map_cons, «check».«anyResumes».eq_def]
    simp only [bind_pure, itemValue, a, ok_bind]
    exact ih b

def armBody : «typed».«TArm» → «typed».«TBody»
  | .«TArm» _ _ b => b

theorem armsResume_is (arms : List «typed».«TArm») (h : «check».«armsResume» arms = some (.ok false)) :
    ∀ arm ∈ arms, «check».«bodyResumes» (armBody arm) = some (.ok false) := by
  induction arms with
  | nil => intro arm m; cases m
  | cons f rest ih =>
    obtain ⟨l, p, body⟩ := f
    rw [«check».«armsResume».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨a, b⟩ := or_no h
    intro arm m
    cases m with
    | head => exact a
    | tail _ m => exact ih b arm m

theorem optionResumes_some (v : Ex) (h : «check».«optionResumes» (some v) = some (.ok false)) :
    «check».«resumes» v = some (.ok false) := by
  rw [«check».«optionResumes».eq_def] at h
  simpa only [bind_pure] using h

/-! ## The analysis of lists -/

theorem inTurn_nil (H : H0) (a : Ans) (h : «check».«inTurn» H [] u = some (.ok a, u)) : a = .«Pending» := by
  rw [«check».«inTurn».eq_def] at h
  simp only [bind_pure] at h
  exact (pure_okE h).symm

theorem inTurn_cons (H : H0) (x : Ex) (xs : List Ex) (a : Ans)
    (h : «check».«inTurn» H (x :: xs) u = some (.ok a, u)) :
    ∃ a1 a2, «check».«exprAnswer» H x u = some (.ok a1, u) ∧ «check».«inTurn» H xs u = some (.ok a2, u) ∧
      a = seqAns a1 a2 := by
  rw [«check».«inTurn».eq_def] at h
  simp only [bind_pure] at h
  obtain ⟨a1, h1, h⟩ := then_ok h
  obtain ⟨a2, h2, h⟩ := then_ok h
  rw [next_is] at h
  exact ⟨a1, a2, h1, h2, (pure_okE (show (pure (seqAns a1 a2) : E S Er Ans) u = some (.ok a, u) from h)).symm⟩

theorem inTurn_run (H : H0) (x : Ex) (xs : List Ex) (a1 a2 : Ans)
    (h1 : «check».«exprAnswer» H x u = some (.ok a1, u)) (h2 : «check».«inTurn» H xs u = some (.ok a2, u)) :
    «check».«inTurn» H (x :: xs) u = some (.ok (seqAns a1 a2), u) := by
  rw [«check».«inTurn».eq_def]
  simp only [bind_pure]
  rw [bind_run, h1]
  change («check».«inTurn» H xs >>= fun b => liftM («check».«next» a1 b)) u = _
  rw [bind_run, h2]
  change (liftM («check».«next» a1 a2) : E S Er Ans) u = _
  rw [next_is]
  rfl

theorem inTurn_empty (H : H0) : «check».«inTurn» H [] u = some (.ok .«Pending», u) := by
  rw [«check».«inTurn».eq_def]; rfl

theorem values_answer (H : H0) : ∀ (fs : List «typed».«TFieldValue») (a : Ans),
    «check».«valuesAnswer» H fs u = some (.ok a, u) → «check».«inTurn» H (fs.map fieldValue) u = some (.ok a, u) := by
  intro fs
  induction fs with
  | nil =>
    intro a h
    rw [«check».«valuesAnswer».eq_def] at h
    simp only [bind_pure] at h
    cases pure_okE h
    exact inTurn_empty H
  | cons f rest ih =>
    intro a h
    obtain ⟨name, v⟩ := f
    rw [«check».«valuesAnswer».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨a1, h1, h⟩ := then_ok h
    obtain ⟨a2, h2, h⟩ := then_ok h
    rw [next_is] at h
    have is := lifted_ok h
    cases is
    exact inTurn_run H v _ a1 a2 h1 (ih a2 h2)

theorem items_answer (H : H0) : ∀ (is : List «typed».«TItem») (a : Ans),
    «check».«itemsAnswer» H is u = some (.ok a, u) → «check».«inTurn» H (is.map itemValue) u = some (.ok a, u) := by
  intro fs
  induction fs with
  | nil =>
    intro a h
    rw [«check».«itemsAnswer».eq_def] at h
    simp only [bind_pure] at h
    cases pure_okE h
    exact inTurn_empty H
  | cons f rest ih =>
    intro a h
    obtain ⟨spread, v⟩ := f
    rw [«check».«itemsAnswer».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨a1, h1, h⟩ := then_ok h
    obtain ⟨a2, h2, h⟩ := then_ok h
    rw [next_is] at h
    have is := lifted_ok h
    cases is
    exact inTurn_run H v _ a1 a2 h1 (ih a2 h2)

/-! ## Each in turn -/

theorem all_good (H : H0) (values : List Ex) (ch : List Int)
    (each : ∀ x ∈ values, ∀ done k s t r, «claims».«runExpr» H x done ch k s = some (.ok r, t) →
      Good done r.«end» («check».«resumes» x) («check».«exprAnswer» H x)) :
    ∀ (n : Nat) (start : Int) (done : Bool) (k : Int) (s t : S) (r : Run), values.length - start.toNat = n →
      0 ≤ start → «claims».«runAll» H values start done ch k s = some (.ok r, t) →
      Good done r.«end» («check».«anyResumes» (values.drop start.toNat)) («check».«inTurn» H (values.drop start.toNat)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro start done k s t r hn nonneg h
    rw [«claims».«runAll».eq_def] at h
    simp only [show ¬start < 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
    by_cases past : start ≥ Trellis.length values
    · simp only [past, decide_true, ↓reduceIte] at h
      cases pure_okE h
      have empty : values.drop start.toNat = [] := by
        apply List.drop_eq_nil_of_le
        unfold Trellis.length at past
        simp at past; omega
      rw [empty]
      refine ⟨fun _ => rfl, still_mono done, fun a ha => ?_⟩
      rw [inTurn_nil H a ha]
      exact spec_still done
    · simp only [past, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
      obtain ⟨x, hx, h⟩ := then_ok h
      have at' := lifted_ok hx
      obtain ⟨dropped, _⟩ := index_drop at'
      have mem := index_mem at'
      obtain ⟨one, h1, h⟩ := then_ok h
      have first := each x mem _ _ _ _ _ h1
      have lt : start.toNat < values.length := by
        unfold Trellis.length at past
        simp at past; omega
      rw [dropped]
      have rest : ∀ now, one.«end» = .«Goes» now →
          r.«end» = r.«end» ∧ Good now r.«end» («check».«anyResumes» (values.drop (start.toNat + 1)))
            («check».«inTurn» H (values.drop (start.toNat + 1))) := by
        intro now e
        rw [e] at h
        simp only at h
        obtain ⟨next, hnext, h⟩ := then_ok h
        have nextIs := add_ok (lifted_ok hnext)
        have nat : next.toNat = start.toNat + 1 := by omega
        have := ih (values.length - next.toNat) (by omega) next now _ _ _ r rfl (by omega) h
        rw [nat] at this
        exact ⟨rfl, this⟩
      have whole : r.«end» = follow one.«end» r.«end» := by
        cases e : one.«end» with
        | «Goes» now => rfl
        | «Left» f =>
          rw [e] at h; simp only at h
          cases pure_okE h
          simp [follow, e]
        | «Stopped» =>
          rw [e] at h; simp only at h
          cases pure_okE h
          simp [follow, e]
      have ended : ∀ (P : End → Prop), P (follow one.«end» r.«end») → P r.«end» := fun P p => by
        rw [whole]; exact p
      refine ⟨fun q => ?_, fun d => ?_, fun a ha => ?_⟩
      · obtain ⟨q1, q2⟩ := anyResumes_cons _ _ q
        exact ended (Keeps done) (seq_keeps (first.1 q1) (fun now e => (rest now e).2.1 q2))
      · exact ended Safe (seq_mono first.2.1 (fun now e n => (rest now e).2.2.1 n) d)
      · obtain ⟨a1, a2, e1, e2, is⟩ := inTurn_cons H _ _ _ ha
        rw [is]
        exact ended (Spec (seqAns a1 a2) done) (seq_spec (first.2.2 a1 e1)
          (fun now e n => (rest now e).2.2.1 n) (fun now e _ => (rest now e).2.2.2 a2 e2))

theorem arms_answer (H : H0) : ∀ (arms : List «typed».«TArm») (a : Ans),
    «check».«armsAnswer» H arms u = some (.ok a, u) → ∀ arm ∈ arms, ∃ aa,
      «check».«bodyAnswer» H (armBody arm) u = some (.ok aa, u) ∧ ∀ done e, Spec aa done e → Spec a done e := by
  intro arms
  induction arms with
  | nil => intro a _ arm m; cases m
  | cons first rest ih =>
    intro a h arm m
    rw [«check».«armsAnswer».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨a1, h1, h⟩ := then_ok h
    obtain ⟨a2, h2, h⟩ := then_ok h
    rw [together_is] at h
    have is : bothAns a1 a2 = a := pure_okE (show (pure (bothAns a1 a2) : E S Er Ans) u = some (.ok a, u) from h)
    subst is
    cases m with
    | head =>
      obtain ⟨l, p, body⟩ := first
      rw [«check».«armAnswer».eq_def] at h1
      simp only [bind_pure] at h1
      exact ⟨a1, h1, fun _ _ s => both_left s⟩
    | tail _ m =>
      obtain ⟨aa, h3, up⟩ := ih a2 h2 arm m
      exact ⟨aa, h3, fun done e s => both_right (up done e s)⟩

theorem exits_answer (H : H0) : ∀ (clauses : List «typed».«TClause»),
    «check».«exitsAnswer» H clauses u = some (.ok .«Answered», u) →
      ∀ c ∈ clauses, «check».«exitAnswer» H c u = some (.ok .«Answered», u) := by
  intro clauses
  induction clauses with
  | nil => intro _ c m; cases m
  | cons first rest ih =>
    intro h c m
    rw [«check».«exitsAnswer».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨a1, h1, h⟩ := then_ok h
    obtain ⟨a2, h2, h⟩ := then_ok h
    rw [together_is] at h
    have is : bothAns a1 a2 = .«Answered» :=
      pure_okE (show (pure (bothAns a1 a2) : E S Er Ans) u = some (.ok .«Answered», u) from h)
    have both : a1 = .«Answered» ∧ a2 = .«Answered» := by
      revert is; cases a1 <;> cases a2 <;> decide
    cases m with
    | head => rw [← both.1]; exact h1
    | tail _ m => exact ih (by rw [← both.2]; exact h2) c m

/-! ## A step with one part, and a step after another -/

theorem good_leaf (done : Bool) (quiet : M Bool) (answer : E S Er Ans)
    (pending : ∀ a, answer u = some (.ok a, u) → a = .«Pending») : Good done (.«Goes» done) quiet answer :=
  ⟨fun _ => rfl, still_mono done, fun a h => by rw [pending a h]; exact spec_still done⟩

/-- Two parts in turn, where the analysis takes `next` of theirs. -/
theorem good_seq {done : Bool} {one r : Run} {q q1 q2 : M Bool} {ans ans1 ans2 : E S Er Ans}
    (first : Good done one.«end» q1 ans1)
    (rest : ∀ now, one.«end» = .«Goes» now → Good now r.«end» q2 ans2)
    (whole : r.«end» = follow one.«end» r.«end»)
    (quiet : q = some (.ok false) → q1 = some (.ok false) ∧ q2 = some (.ok false))
    (answers : ∀ a, ans u = some (.ok a, u) → ∃ a1 a2, ans1 u = some (.ok a1, u) ∧
      (a1 = .«Pending» → ans2 u = some (.ok a2, u)) ∧ a = seqAns a1 a2) :
    Good done r.«end» q ans := by
  have ended : ∀ (P : End → Prop), P (follow one.«end» r.«end») → P r.«end» := fun P p => by
    rw [whole]; exact p
  refine ⟨fun h => ?_, fun d => ?_, fun a ha => ?_⟩
  · obtain ⟨h1, h2⟩ := quiet h
    exact ended (Keeps done) (seq_keeps (first.1 h1) (fun now e => (rest now e).1 h2))
  · exact ended Safe (seq_mono first.2.1 (fun now e n => (rest now e).2.1 n) d)
  · obtain ⟨a1, a2, e1, e2, is⟩ := answers a ha
    rw [is]
    exact ended (Spec (seqAns a1 a2) done) (seq_spec (first.2.2 a1 e1)
      (fun now e n => (rest now e).2.1 n) (fun now e p => (rest now e).2.2 a2 (e2 p)))

theorem good_as {done : Bool} {e : End} {q q1 : M Bool} {ans ans1 : E S Er Ans} (part : Good done e q1 ans1)
    (quiet : q = some (.ok false) → q1 = some (.ok false))
    (answers : ∀ a, ans u = some (.ok a, u) → ans1 u = some (.ok a, u)) : Good done e q ans :=
  ⟨fun h => part.1 (quiet h), part.2.1, fun a h => part.2.2 a (answers a h)⟩

/-! ## Sequences of statements -/

theorem sequence_nil (H : H0) (a : Ans) (h : «check».«sequenceAnswer» H [] u = some (.ok a, u)) : a = .«Pending» := by
  rw [«check».«sequenceAnswer».eq_def] at h
  simp only [bind_pure] at h
  exact (pure_okE h).symm

theorem sequence_cons (H : H0) (x : «typed».«TStmt») (xs : List «typed».«TStmt») (a : Ans)
    (h : «check».«sequenceAnswer» H (x :: xs) u = some (.ok a, u)) :
    ∃ a1 a2, «check».«statementAnswer» H x u = some (.ok a1, u) ∧
      (a1 = .«Pending» → «check».«sequenceAnswer» H xs u = some (.ok a2, u)) ∧ a = seqAns a1 a2 := by
  rw [«check».«sequenceAnswer».eq_def] at h
  simp only [bind_pure] at h
  obtain ⟨a1, h1, h⟩ := then_ok h
  rw [«check».«after».eq_def] at h
  simp only [bind_pure] at h
  by_cases p : a1 = .«Pending»
  · subst p
    exact ⟨.«Pending», a, h1, fun _ => h, rfl⟩
  · have no : (a1 == («check».«Answer».«Pending» : Ans)) = false := by
      revert p; cases a1 <;> intro p <;> first | rfl | exact absurd rfl p
    rw [no] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have is := pure_okE h
    exact ⟨a1, .«Pending», h1, fun q => absurd q p, by rw [seq_pending]; exact is.symm⟩

theorem statements_good (H : H0) (statements : List «typed».«TStmt») (ch : List Int)
    (each : ∀ x ∈ statements, ∀ done k s t r, «claims».«runStatement» H x done ch k s = some (.ok r, t) →
      Good done r.«end» («check».«statementResumes» x) («check».«statementAnswer» H x)) :
    ∀ (n : Nat) (start : Int) (done : Bool) (k : Int) (s t : S) (r : Run), statements.length - start.toNat = n →
      0 ≤ start → «claims».«runStatements» H statements start done ch k s = some (.ok r, t) →
      Good done r.«end» («check».«statementsResume» (statements.drop start.toNat))
        («check».«sequenceAnswer» H (statements.drop start.toNat)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro start done k s t r hn nonneg h
    rw [«claims».«runStatements».eq_def] at h
    simp only [show ¬start < 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
    by_cases past : start ≥ Trellis.length statements
    · simp only [past, decide_true, ↓reduceIte] at h
      cases pure_okE h
      have empty : statements.drop start.toNat = [] := by
        apply List.drop_eq_nil_of_le
        unfold Trellis.length at past
        simp at past; omega
      rw [empty]
      exact good_leaf _ _ _ (fun a ha => sequence_nil H a ha)
    · simp only [past, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
      obtain ⟨x, hx, h⟩ := then_ok h
      have at' := lifted_ok hx
      obtain ⟨dropped, _⟩ := index_drop at'
      have mem := index_mem at'
      obtain ⟨one, h1, h⟩ := then_ok h
      have first := each x mem _ _ _ _ _ h1
      have lt : start.toNat < statements.length := by
        unfold Trellis.length at past
        simp at past; omega
      rw [dropped]
      have rest : ∀ now, one.«end» = .«Goes» now →
          Good now r.«end» («check».«statementsResume» (statements.drop (start.toNat + 1)))
            («check».«sequenceAnswer» H (statements.drop (start.toNat + 1))) := by
        intro now e
        rw [e] at h
        simp only at h
        obtain ⟨next, hnext, h⟩ := then_ok h
        have nextIs := add_ok (lifted_ok hnext)
        have nat : next.toNat = start.toNat + 1 := by omega
        have := ih (statements.length - next.toNat) (by omega) next now _ _ _ r rfl (by omega) h
        rwa [nat] at this
      have whole : r.«end» = follow one.«end» r.«end» := by
        cases e : one.«end» with
        | «Goes» now => rfl
        | «Left» f =>
          rw [e] at h; simp only at h
          cases pure_okE h
          simp [follow, e]
        | «Stopped» =>
          rw [e] at h; simp only at h
          cases pure_okE h
          simp [follow, e]
      refine good_seq first rest whole (fun q => ?_) (fun a ha => sequence_cons H _ _ _ ha)
      rw [«check».«statementsResume».eq_def] at q
      simp only [bind_pure] at q
      exact or_no q

/-! ## Every part of a clause -/

def clauseBody : «typed».«TClause» → «typed».«TBody»
  | .«TClause» _ _ _ _ _ _ b _ _ => b

theorem clause_smaller (c : «typed».«TClause») : sizeOf (clauseBody c) < sizeOf c := by
  cases c; simp [clauseBody] <;> omega

theorem arm_smaller (a : «typed».«TArm») : sizeOf (armBody a) < sizeOf a := by
  cases a; simp [armBody] <;> omega

theorem field_smaller (f : «typed».«TFieldValue») : sizeOf (fieldValue f) < sizeOf f := by
  cases f; simp [fieldValue] <;> omega

theorem item_smaller (f : «typed».«TItem») : sizeOf (itemValue f) < sizeOf f := by
  cases f; simp [itemValue] <;> omega

abbrev ExprGood (H : H0) (ch : List Int) (x : Ex) : Prop :=
  ∀ done k s t r, «claims».«runExpr» H x done ch k s = some (.ok r, t) →
    Good done r.«end» («check».«resumes» x) («check».«exprAnswer» H x)

abbrev BodyGood (H : H0) (ch : List Int) (x : «typed».«TBody») : Prop :=
  ∀ done k s t r, «claims».«runBody» H x done ch k s = some (.ok r, t) →
    Good done r.«end» («check».«bodyResumes» x) («check».«bodyAnswer» H x)

theorem values_good (H : H0) (ch : List Int) (values : List Ex) (each : ∀ x ∈ values, ExprGood H ch x)
    (done : Bool) (k : Int) (s t : S) (r : Run)
    (h : «claims».«runAll» H values 0 done ch k s = some (.ok r, t)) :
    Good done r.«end» («check».«anyResumes» values) («check».«inTurn» H values) := by
  have := all_good H values ch each _ 0 done k s t r rfl (by omega) h
  simpa using this

theorem option_good (H : H0) (ch : List Int) (v : Option Ex) (each : ∀ x, v = some x → ExprGood H ch x)
    (done : Bool) (k : Int) (s t : S) (r : Run)
    (h : «claims».«runOption» H v done ch k s = some (.ok r, t)) :
    Good done r.«end» («check».«optionResumes» v) («check».«optionAnswer» H v) := by
  rw [«claims».«runOption».eq_def] at h
  cases v with
  | none =>
    simp only [bind_pure] at h
    cases pure_okE h
    refine good_leaf _ _ _ (fun a ha => ?_)
    rw [«check».«optionAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    exact (pure_okE ha).symm
  | some x =>
    simp only [bind_pure] at h
    refine good_as (each x rfl _ _ _ _ _ h) (optionResumes_some x) (fun a ha => ?_)
    rw [«check».«optionAnswer».eq_def] at ha
    simpa only [bind_pure] using ha

theorem arm_good (H : H0) (ch : List Int) (arms : List «typed».«TArm»)
    (each : ∀ arm ∈ arms, BodyGood H ch (armBody arm)) (done : Bool) (k : Int) (s t : S) (r : Run)
    (h : «claims».«runArm» H arms done ch k s = some (.ok r, t)) :
    Good done r.«end» («check».«armsResume» arms) («check».«armsAnswer» H arms) := by
  rw [«claims».«runArm».eq_def] at h
  by_cases none : (Trellis.length arms == 0) = true
  · simp only [none, ↓reduceIte] at h
    cases pure_okE h
    exact ⟨fun _ => trivial, fun _ => safe_stopped, fun a _ => spec_stopped _ _⟩
  · simp only [none, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
    have taken : ∀ i : Int, ((liftM (Trellis.index arms i) : E S Er _) >>= fun arm =>
        match arm with
          | .«TArm» _ _ body => do
            let next ← (liftM (add k 1) : E S Er _)
            «claims».«runBody» H body done ch next) u = some (.ok r, u) →
        Good done r.«end» («check».«armsResume» arms) («check».«armsAnswer» H arms) := by
      intro i h
      obtain ⟨arm, ha, h⟩ := then_ok h
      have mem := index_mem (lifted_ok ha)
      obtain ⟨l, p, body⟩ := arm
      simp only at h
      obtain ⟨next, _, h⟩ := then_ok h
      have part := each _ mem _ _ _ _ _ h
      refine ⟨fun q => part.1 (armsResume_is arms q _ mem), part.2.1, fun a ha => ?_⟩
      obtain ⟨aa, h3, up⟩ := arms_answer H arms a ha _ mem
      exact up _ _ (part.2.2 aa h3)
    obtain ⟨chosen, _, h⟩ := then_ok h
    split at h
    · split at h
      · exact taken _ h
      · exact taken _ h
    · exact taken _ h

theorem leaving_is (a : Ans) :
    «check».«leaving» a = pure (if a = .«Answered» then .«Answered» else .«Missed») := by
  cases a <;> unfold «check».«leaving» <;> rw [«check».«isAnswered».eq_def] <;> rfl

theorem try_good (H : H0) (ch : List Int) (tried : «typed».«TBlock») (clauses : List «typed».«TClause»)
    (names : List Text) (line : Int)
    (block : ∀ done k s t r, «claims».«runBlock» H tried done ch k s = some (.ok r, t) →
      Good done r.«end» («check».«blockResumes» tried) («check».«blockAnswer» H tried))
    (inner : ∀ c ∈ clauses, BodyGood H ch (clauseBody c))
    (done : Bool) (k : Int) (s t : S) (r : Run)
    (h : «claims».«runTry» H tried clauses done ch k s = some (.ok r, t)) :
    Good done r.«end» («check».«statementResumes» (.«TTry» line tried clauses names))
      («check».«statementAnswer» H (.«TTry» line tried clauses names)) := by
  have quiet : «check».«statementResumes» (.«TTry» line tried clauses names) = some (.ok false) →
      «check».«blockResumes» tried = some (.ok false) := by
    intro q
    rw [«check».«statementResumes».eq_def] at q
    simpa only [bind_pure] using q
  -- the analysis says `Answered` only where the block and every way out do
  have answered : ∀ a, «check».«statementAnswer» H (.«TTry» line tried clauses names) u = some (.ok a, u) →
      ∀ d e, («check».«blockAnswer» H tried u = some (.ok .«Answered», u) →
        «check».«exitsAnswer» H clauses u = some (.ok .«Answered», u) → Safe e) → Spec a d e := by
    intro a ha d e safe
    rw [«check».«statementAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    obtain ⟨a1, h1, ha⟩ := then_ok ha
    obtain ⟨a2, h2, ha⟩ := then_ok ha
    rw [together_is] at ha
    change (liftM («check».«leaving» (bothAns a1 a2)) : E S Er Ans) u = _ at ha
    have is := lifted_ok ha
    rw [leaving_is] at is
    have is : (if bothAns a1 a2 = .«Answered» then .«Answered» else (.«Missed» : Ans)) = a := by
      cases is; rfl
    by_cases all : bothAns a1 a2 = .«Answered»
    · rw [ite_eq_left all] at is
      subst is
      have both : a1 = .«Answered» ∧ a2 = .«Answered» := by
        revert all; cases a1 <;> cases a2 <;> decide
      exact safe (by rw [← both.1]; exact h1) (by rw [← both.2]; exact h2)
    · rw [ite_eq_right all] at is
      subst is; trivial
  -- the block runs, and the clause ends with what it gives
  have tail : ∀ next : Int, ((do
        let run_ ← «claims».«runBlock» H tried done ch next
        match run_.«end» with
          | .«Goes» now => pure («record at end».mk run_.«at» (.«Left» now))
          | .«Left» _ => pure run_
          | .«Stopped» => pure run_) : E S Er Run) u = some (.ok r, u) →
      Good done r.«end» («check».«statementResumes» (.«TTry» line tried clauses names))
        («check».«statementAnswer» H (.«TTry» line tried clauses names)) := by
    intro next h
    obtain ⟨one, h1, h⟩ := then_ok h
    have part := block _ _ _ _ _ h1
    have same : (Keeps done one.«end» → Keeps done r.«end») ∧ (Safe one.«end» → Safe r.«end») := by
      cases e : one.«end» with
      | «Goes» now =>
        rw [e] at h; simp only at h
        cases pure_okE h
        refine ⟨fun k => k, fun p => ?_⟩
        cases now
        · exact absurd rfl p.1
        · exact safe_left
      | «Left» f =>
        rw [e] at h; simp only at h
        cases pure_okE h
        rw [e]; exact ⟨id, id⟩
      | «Stopped» =>
        rw [e] at h; simp only at h
        cases pure_okE h
        rw [e]; exact ⟨id, id⟩
    refine ⟨fun q => same.1 (part.1 (quiet q)), fun d => same.2 (part.2.1 d), fun a ha => ?_⟩
    exact answered a ha _ _ (fun b _ => same.2 (part.2.2 _ b))
  rw [«claims».«runTry».eq_def] at h
  obtain ⟨chosen, _, h⟩ := then_ok h
  simp only [pure_bind] at h
  have on : ∀ h : ((do
        let next ← (liftM (add k 1) : E S Er _)
        let run_ ← «claims».«runBlock» H tried done ch next
        match run_.«end» with
          | .«Goes» now => pure («record at end».mk run_.«at» (.«Left» now))
          | .«Left» _ => pure run_
          | .«Stopped» => pure run_) : E S Er Run) u = some (.ok r, u),
      Good done r.«end» («check».«statementResumes» (.«TTry» line tried clauses names))
        («check».«statementAnswer» H (.«TTry» line tried clauses names)) := by
    intro h
    obtain ⟨next, _, h⟩ := then_ok h
    exact tail next h
  split at h
  · split at h
    · obtain ⟨i, _, h⟩ := then_ok h
      obtain ⟨c, hc, h⟩ := then_ok h
      have mem := index_mem (lifted_ok hc)
      obtain ⟨c0, c1, c2, c3, isDirect, c5, body, c7, c8⟩ := c
      simp only at h
      split at h
      · rename_i indirect
        have indirect : isDirect = false := by simpa using indirect
        obtain ⟨next, _, h⟩ := then_ok h
        obtain ⟨one, h1, h⟩ := then_ok h
        have part := inner _ mem _ _ _ _ _ h1
        have whole : r.«end» = .«Stopped» ∨ (r.«end» = .«Left» done ∧ one.«end» ≠ .«Stopped») := by
          cases e : one.«end» with
          | «Goes» now =>
            rw [e] at h; simp only at h
            cases pure_okE h
            exact .inr ⟨rfl, by intro x; cases x⟩
          | «Left» f =>
            rw [e] at h; simp only at h
            cases pure_okE h
            exact .inr ⟨rfl, by intro x; cases x⟩
          | «Stopped» =>
            rw [e] at h; simp only at h
            cases pure_okE h
            exact .inl e
        have kept : (r.«end» = .«Stopped» ∨ r.«end» = .«Left» done) := by
          rcases whole with w | ⟨w, _⟩
          · exact .inl w
          · exact .inr w
        refine ⟨fun _ => ?_, fun d => ?_, fun a ha => answered a ha _ _ (fun _ exits => ?_)⟩
        · rcases kept with w | w <;> rw [w]
          · trivial
          · rfl
        · rcases kept with w | w <;> rw [w]
          · exact safe_stopped
          · subst d; exact safe_left
        · rcases whole with w | ⟨_, goes⟩
          · rw [w]; exact safe_stopped
          · exfalso
            have out := exits_answer H clauses exits _ mem
            rw [«check».«exitAnswer».eq_def] at out
            simp only [bind_pure, indirect, Bool.false_eq_true, ↓reduceIte] at out
            obtain ⟨resumed, hres, out⟩ := then_ok out
            have res := lifted_ok hres
            cases resumed
            · simp only [Bool.not_false, ↓reduceIte] at out
              obtain ⟨always, hal, out⟩ := then_ok out
              have out := lifted_ok out
              rw [«check».«answeredIf».eq_def] at out
              cases always
              · cases out
              rw [«check».«alwaysAnswers».eq_def] at hal
              try simp only [bind_pure] at hal
              obtain ⟨ans, hans, hal⟩ := then_ok hal
              have isd := lifted_ok hal
              rw [«check».«isAnswered».eq_def] at isd
              have : ans = .«Answered» := by
                revert isd; cases ans <;> intro x <;> first | rfl | cases x
              subst this
              have safe : Safe one.«end» := part.2.2 _ hans
              have keeps : Keeps false one.«end» := part.1 res
              cases e : one.«end» with
              | «Goes» f =>
                rw [e] at safe keeps
                have : f = false := keeps
                subst this; exact safe.1 rfl
              | «Left» f =>
                rw [e] at safe keeps
                have : f = false := keeps
                subst this; exact safe.2 rfl
              | «Stopped» => exact goes e
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind] at out
              have out := lifted_ok out
              rw [«check».«answeredIf».eq_def] at out
              cases out
      · exact on h
    · exact on h
  · exact on h

theorem never_after {never : Bool} {a1 a : Ans}
    (h : (liftM («check».«answeredIf» never) >>= fun b =>
          (liftM («check».«next» a1 b) : E S Er Ans)) u = some (.ok a, u)) :
    a = seqAns a1 (if never then .«Answered» else .«Pending») := by
  obtain ⟨b, hb, h⟩ := then_ok h
  have isb := lifted_ok hb
  rw [«check».«answeredIf».eq_def] at isb
  rw [next_is] at h
  have is := lifted_ok h
  cases is
  cases never <;> (cases isb; rfl)

/-- A step that goes on only where the first part does. -/
theorem good_chain {done : Bool} {one r : Run} {q q1 q2 : M Bool} {ans ans1 ans2 : E S Er Ans}
    (first : Good done one.«end» q1 ans1)
    (stays : (∀ n, one.«end» ≠ .«Goes» n) → r = one)
    (rest : ∀ now, one.«end» = .«Goes» now → Good now r.«end» q2 ans2)
    (quiet : q = some (.ok false) → q1 = some (.ok false) ∧ q2 = some (.ok false))
    (answers : ∀ a, ans u = some (.ok a, u) → ∃ a1 a2, ans1 u = some (.ok a1, u) ∧
      (a1 = .«Pending» → ans2 u = some (.ok a2, u)) ∧ a = seqAns a1 a2) :
    Good done r.«end» q ans := by
  refine good_seq first rest ?_ quiet answers
  cases e : one.«end» with
  | «Goes» n => rfl
  | «Left» f =>
    have := stays (by rw [e]; intro n h; cases h)
    subst this; simp [follow, e]
  | «Stopped» =>
    have := stays (by rw [e]; intro n h; cases h)
    subst this; simp [follow, e]

/-- A branch that was taken stands for the answer its analysis is part of. -/
theorem good_via {done : Bool} {e : End} {q q1 : M Bool} {ans ans1 : E S Er Ans} (part : Good done e q1 ans1)
    (quiet : q = some (.ok false) → q1 = some (.ok false))
    (answers : ∀ a, ans u = some (.ok a, u) →
      ∃ a1, ans1 u = some (.ok a1, u) ∧ (Spec a1 done e → Spec a done e)) : Good done e q ans :=
  ⟨fun h => part.1 (quiet h), part.2.1, fun a h => by
    obtain ⟨a1, h1, up⟩ := answers a h
    exact up (part.2.2 a1 h1)⟩

def bothOf (x y : E S Er Ans) : E S Er Ans := x >>= fun a => y >>= fun b => pure (bothAns a b)

theorem bothOf_ok {x y : E S Er Ans} {c : Ans} (h : bothOf x y u = some (.ok c, u)) :
    ∃ a b, x u = some (.ok a, u) ∧ y u = some (.ok b, u) ∧ c = bothAns a b := by
  obtain ⟨a, h1, h⟩ := then_ok h
  obtain ⟨b, h2, h⟩ := then_ok h
  exact ⟨a, b, h1, h2, (pure_okE h).symm⟩

theorem both_via {x y : E S Er Ans} {done : Bool} {e : End} {q q1 : M Bool} (part : Good done e q1 x)
    (quiet : q = some (.ok false) → q1 = some (.ok false)) : Good done e q (bothOf x y) :=
  good_via part quiet (fun c h => by
    obtain ⟨a, b, h1, _, is⟩ := bothOf_ok h
    exact ⟨a, h1, fun s => is ▸ both_left s⟩)

theorem via_both {x y : E S Er Ans} {done : Bool} {e : End} {q q1 : M Bool} (part : Good done e q1 y)
    (quiet : q = some (.ok false) → q1 = some (.ok false)) : Good done e q (bothOf x y) :=
  good_via part quiet (fun c h => by
    obtain ⟨a, b, _, h2, is⟩ := bothOf_ok h
    exact ⟨b, h2, fun s => is ▸ both_right s⟩)

syntax "stays " ident ident : tactic
macro_rules
  | `(tactic| stays $h:ident $one:ident) => `(tactic|
      (intro ne
       cases e : «record at end».«end» $one:ident with
       | «Goes» n => exact absurd e (ne n)
       | «Left» f => rw [e] at $h:ident; exact (pure_okE $h).symm
       | «Stopped» => rw [e] at $h:ident; exact (pure_okE $h).symm))

mutual

theorem good_expr (H : H0) (ch : List Int) : (e : Ex) → ExprGood H ch e
  | .«TExpr» line kind coercion node => by
    intro done k s t r h
    rw [«claims».«runExpr».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨one, h1, h⟩ := then_ok h
    have part := good_node H ch node done k _ _ _ h1
    simp only [pure_bind] at h
    rw [quiet_expr]
    have answer : ∀ a, «check».«exprAnswer» H (.«TExpr» line kind coercion node) u = some (.ok a, u) →
        ∃ a1 never, «check».«nodeAnswer» H node u = some (.ok a1, u) ∧
          «types».«isNever» H kind u = some (.ok never, u) ∧
          a = seqAns a1 (if never then .«Answered» else .«Pending») := by
      intro a ha
      rw [«check».«exprAnswer».eq_def] at ha
      simp only [bind_pure] at ha
      obtain ⟨a1, e1, ha⟩ := then_ok ha
      obtain ⟨never, e2, ha⟩ := then_ok ha
      exact ⟨a1, never, e1, e2, never_after ha⟩
    cases ending : one.«end» with
    | «Goes» now =>
      rw [ending] at h; simp only at h
      obtain ⟨never, hn, h⟩ := then_ok h
      cases never
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases pure_okE h
        refine ⟨part.1, part.2.1, fun a ha => ?_⟩
        obtain ⟨a1, n2, e1, e2, is⟩ := answer a ha
        rw [hn] at e2
        cases e2
        simp only [Bool.false_eq_true, ↓reduceIte, seq_pending] at is
        subst is
        exact part.2.2 _ e1
      · simp only [↓reduceIte] at h
        cases pure_okE h
        refine ⟨fun _ => trivial, fun _ => safe_stopped, fun a _ => spec_stopped _ _⟩
    | «Left» f =>
      rw [ending] at h; simp only at h
      cases pure_okE h
      refine ⟨part.1, part.2.1, fun a ha => ?_⟩
      obtain ⟨a1, never, e1, _, is⟩ := answer a ha
      have first := part.2.2 _ e1
      rw [ending] at first ⊢
      subst is
      cases never
      · simp only [Bool.false_eq_true, ↓reduceIte, seq_pending]; exact first
      · cases a1
        · exact first
        · change Safe _
          rcases first with x | x | ⟨g, x, _⟩
          · cases x
          · rw [x]; exact safe_left
          · cases x
        · trivial
    | «Stopped» =>
      rw [ending] at h; simp only at h
      cases pure_okE h
      refine ⟨part.1, part.2.1, fun a _ => ?_⟩
      rw [ending]; exact spec_stopped _ _
termination_by x => sizeOf x

theorem good_body (H : H0) (ch : List Int) (body : «typed».«TBody») : BodyGood H ch body := by
  intro done k s t r h
  rw [«claims».«runBody».eq_def] at h
  cases body with
  | «TExprBody» e =>
    simp only [bind_pure] at h
    have part := good_expr H ch e _ _ _ _ _ h
    refine good_as part (fun q => ?_) (fun a ha => ?_)
    · rw [«check».«bodyResumes».eq_def] at q; simpa only [bind_pure] using q
    · rw [«check».«bodyAnswer».eq_def] at ha; simpa only [bind_pure] using ha
  | «TBlockBody» code =>
    simp only [bind_pure] at h
    have part := good_block H ch code _ _ _ _ _ h
    refine good_as part (fun q => ?_) (fun a ha => ?_)
    · rw [«check».«bodyResumes».eq_def] at q; simpa only [bind_pure] using q
    · rw [«check».«bodyAnswer».eq_def] at ha; simpa only [bind_pure] using ha
termination_by sizeOf body

theorem good_block (H : H0) (ch : List Int) : (code : «typed».«TBlock») →
    ∀ done k s t r, «claims».«runBlock» H code done ch k s = some (.ok r, t) →
      Good done r.«end» («check».«blockResumes» code) («check».«blockAnswer» H code)
  | .«TBlock» line statements returns => by
    intro done k s t r h
    rw [«claims».«runBlock».eq_def] at h
    simp only [bind_pure] at h
    have part := statements_good H statements ch (fun x hx => good_stmt H ch x) _ 0 done k _ _ r rfl (by omega) h
    simp only [Int.toNat_zero, List.drop_zero] at part
    refine good_as part (fun q => ?_) (fun a ha => ?_)
    · rw [«check».«blockResumes».eq_def] at q; simpa only [bind_pure] using q
    · rw [«check».«blockAnswer».eq_def] at ha; simpa only [bind_pure] using ha
termination_by x => sizeOf x
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hx; omega

theorem good_stmt (H : H0) (ch : List Int) : (one : «typed».«TStmt») →
    ∀ done k s t r, «claims».«runStatement» H one done ch k s = some (.ok r, t) →
      Good done r.«end» («check».«statementResumes» one) («check».«statementAnswer» H one) := fun one => by
  intro done k s t r h
  rw [«claims».«runStatement».eq_def] at h
  match shape : one with
  | .«TLet» l n value a b =>
    simp only [bind_pure] at h
    have part := good_expr H ch value _ _ _ _ _ h
    refine good_as part (fun q => ?_) (fun x hx => ?_)
    · rw [«check».«statementResumes».eq_def] at q; simpa only [bind_pure] using q
    · rw [«check».«statementAnswer».eq_def] at hx; simpa only [bind_pure] using hx
  | .«TExprStmt» l value =>
    simp only [bind_pure] at h
    have part := good_expr H ch value _ _ _ _ _ h
    refine good_as part (fun q => ?_) (fun x hx => ?_)
    · rw [«check».«statementResumes».eq_def] at q; simpa only [bind_pure] using q
    · rw [«check».«statementAnswer».eq_def] at hx; simpa only [bind_pure] using hx
  | .«TTry» l tried clauses names =>
    simp only [bind_pure] at h
    exact try_good H ch tried clauses names l (good_block H ch tried)
      (fun c hc => good_body H ch (clauseBody c)) done k s t r h
  | .«TReturn» l value =>
    simp only [bind_pure] at h
    obtain ⟨run, h1, h⟩ := then_ok h
    have part := option_good H ch value (fun x hx => good_expr H ch x) _ _ _ _ _ h1
    try simp only [pure_bind] at h
    have same : (Keeps done run.«end» → Keeps done r.«end») ∧ (Safe run.«end» → Safe r.«end») := by
      cases e : run.«end» with
      | «Goes» now =>
        rw [e] at h; simp only at h
        cases pure_okE h
        refine ⟨fun k => k, fun p => ?_⟩
        cases now
        · exact absurd rfl p.1
        · exact safe_left
      | «Left» f =>
        rw [e] at h; simp only at h
        cases pure_okE h
        rw [e]; exact ⟨id, id⟩
      | «Stopped» =>
        rw [e] at h; simp only at h
        cases pure_okE h
        rw [e]; exact ⟨id, id⟩
    refine ⟨fun q => same.1 (part.1 ?_), fun d => same.2 (part.2.1 d), fun a ha => ?_⟩
    · rw [«check».«statementResumes».eq_def] at q; simpa only [bind_pure] using q
    rw [«check».«statementAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    obtain ⟨a1, e1, ha⟩ := then_ok ha
    have is := lifted_ok ha
    rw [leaving_is] at is
    by_cases all : a1 = .«Answered»
    · rw [ite_eq_left all] at is
      cases is
      subst all
      exact same.2 (part.2.2 _ e1)
    · rw [ite_eq_right all] at is
      cases is; trivial
  | .«TIf» l condition yes otherwise =>
    simp only [bind_pure] at h
    obtain ⟨first, h1, h⟩ := then_ok h
    have part := good_expr H ch condition _ _ _ _ _ h1
    simp only [pure_bind] at h
    have answers : ∀ a, «check».«statementAnswer» H (.«TIf» l condition yes otherwise) u = some (.ok a, u) →
        ∃ a1 a2 a3, «check».«exprAnswer» H condition u = some (.ok a1, u) ∧
          «check».«blockAnswer» H yes u = some (.ok a2, u) ∧
          «check».«elseAnswer» H otherwise u = some (.ok a3, u) ∧ a = seqAns a1 (bothAns a2 a3) := by
      intro a ha
      rw [«check».«statementAnswer».eq_def] at ha
      simp only [bind_pure] at ha
      obtain ⟨a1, e1, ha⟩ := then_ok ha
      obtain ⟨a2, e2, ha⟩ := then_ok ha
      obtain ⟨a3, e3, ha⟩ := then_ok ha
      obtain ⟨b, eb, ha⟩ := then_ok ha
      rw [together_is] at eb
      have eb := lifted_ok eb
      cases eb
      rw [next_is] at ha
      have is := lifted_ok ha
      cases is
      exact ⟨a1, a2, a3, e1, e2, e3, rfl⟩
    have quiet : «check».«statementResumes» (.«TIf» l condition yes otherwise) = some (.ok false) →
        «check».«resumes» condition = some (.ok false) ∧ «check».«blockResumes» yes = some (.ok false) ∧
          «check».«elseResumes» otherwise = some (.ok false) := by
      intro q
      rw [«check».«statementResumes».eq_def] at q
      simp only [bind_pure] at q
      obtain ⟨x, y⟩ := or_no q
      obtain ⟨y1, y2⟩ := or_no y
      exact ⟨x, y1, y2⟩
    refine good_chain (q := «check».«statementResumes» (.«TIf» l condition yes otherwise))
      (q2 := «check».«statementResumes» (.«TIf» l condition yes otherwise))
      (ans2 := bothOf («check».«blockAnswer» H yes) («check».«elseAnswer» H otherwise)) part ?_ ?_
      (fun q => ⟨(quiet q).1, q⟩) (fun a ha => ?_)
    · intro ne
      cases e : first.«end» with
      | «Goes» n => exact absurd e (ne n)
      | «Left» f => rw [e] at h; exact (pure_okE h).symm
      | «Stopped» => rw [e] at h; exact (pure_okE h).symm
    · intro now e
      rw [e] at h; simp only at h
      obtain ⟨chosen, _, h⟩ := then_ok h
      try simp only [pure_bind] at h
      split at h
      · obtain ⟨next, _, h⟩ := then_ok h
        exact both_via (good_block H ch yes _ _ _ _ _ h) (fun q => (quiet q).2.1)
      · obtain ⟨next, _, h⟩ := then_ok h
        exact via_both (good_else H ch otherwise _ _ _ _ _ h) (fun q => (quiet q).2.2)
    · obtain ⟨a1, a2, a3, e1, e2, e3, is⟩ := answers a ha
      refine ⟨a1, bothAns a2 a3, e1, fun _ => ?_, is⟩
      unfold bothOf
      rw [bind_run, e2]
      change (_ >>= _ : E S Er Ans) u = _
      rw [bind_run, e3]; rfl
termination_by x => sizeOf x
decreasing_by
  all_goals try subst shape
  all_goals try subst hx
  all_goals simp_wf
  all_goals try have := List.sizeOf_lt_of_mem hc
  all_goals try have := clause_smaller c
  all_goals omega

theorem good_else (H : H0) (ch : List Int) (otherwise : «typed».«TElse») :
    ∀ done k s t r, «claims».«runElse» H otherwise done ch k s = some (.ok r, t) →
      Good done r.«end» («check».«elseResumes» otherwise) («check».«elseAnswer» H otherwise) := by
  intro done k s t r h
  rw [«claims».«runElse».eq_def] at h
  cases otherwise with
  | «TNoElse» =>
    simp only [bind_pure] at h
    cases pure_okE h
    refine good_leaf _ _ _ (fun a ha => ?_)
    rw [«check».«elseAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    exact (pure_okE ha).symm
  | «TElseIf» nested =>
    simp only [bind_pure] at h
    refine good_as (good_stmt H ch nested _ _ _ _ _ h) (fun q => ?_) (fun x hx => ?_)
    · rw [«check».«elseResumes».eq_def] at q; simpa only [bind_pure] using q
    · rw [«check».«elseAnswer».eq_def] at hx; simpa only [bind_pure] using hx
  | «TElseBlock» code =>
    simp only [bind_pure] at h
    refine good_as (good_block H ch code _ _ _ _ _ h) (fun q => ?_) (fun x hx => ?_)
    · rw [«check».«elseResumes».eq_def] at q; simpa only [bind_pure] using q
    · rw [«check».«elseAnswer».eq_def] at hx; simpa only [bind_pure] using hx
termination_by sizeOf otherwise

theorem good_node (H : H0) (ch : List Int) (node : «typed».«TNode») :
    ∀ done k s t r, «claims».«runNode» H node done ch k s = some (.ok r, t) →
      Good done r.«end» (quietNode node) («check».«nodeAnswer» H node) := by
  intro done k s t r h
  rw [«claims».«runNode».eq_def] at h
  cases shape : node with
  | «TInt» x0 =>
    rw [shape] at h
    simp only [bind_pure] at h
    cases pure_okE h
    refine good_leaf _ _ _ (fun a ha => ?_)
    rw [«check».«nodeAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    exact (pure_okE ha).symm
  | «TNum» x0 =>
    rw [shape] at h
    simp only [bind_pure] at h
    cases pure_okE h
    refine good_leaf _ _ _ (fun a ha => ?_)
    rw [«check».«nodeAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    exact (pure_okE ha).symm
  | «TStr» x0 =>
    rw [shape] at h
    simp only [bind_pure] at h
    cases pure_okE h
    refine good_leaf _ _ _ (fun a ha => ?_)
    rw [«check».«nodeAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    exact (pure_okE ha).symm
  | «TBool» x0 =>
    rw [shape] at h
    simp only [bind_pure] at h
    cases pure_okE h
    refine good_leaf _ _ _ (fun a ha => ?_)
    rw [«check».«nodeAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    exact (pure_okE ha).symm
  | «TLocal» x0 =>
    rw [shape] at h
    simp only [bind_pure] at h
    cases pure_okE h
    refine good_leaf _ _ _ (fun a ha => ?_)
    rw [«check».«nodeAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    exact (pure_okE ha).symm
  | «TFunctionRef» x0 x1 =>
    rw [shape] at h
    simp only [bind_pure] at h
    cases pure_okE h
    refine good_leaf _ _ _ (fun a ha => ?_)
    rw [«check».«nodeAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    exact (pure_okE ha).symm
  | «TConstantRef» x0 =>
    rw [shape] at h
    simp only [bind_pure] at h
    cases pure_okE h
    refine good_leaf _ _ _ (fun a ha => ?_)
    rw [«check».«nodeAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    exact (pure_okE ha).symm
  | «TConstructValue» x0 x1 =>
    rw [shape] at h
    simp only [bind_pure] at h
    cases pure_okE h
    refine good_leaf _ _ _ (fun a ha => ?_)
    rw [«check».«nodeAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    exact (pure_okE ha).symm
  | «TNullary» x0 =>
    rw [shape] at h
    simp only [bind_pure] at h
    cases pure_okE h
    refine good_leaf _ _ _ (fun a ha => ?_)
    rw [«check».«nodeAnswer».eq_def] at ha
    simp only [bind_pure] at ha
    exact (pure_okE ha).symm
  | «TIs» x y z =>
    rw [shape] at h
    simp only [bind_pure] at h
    refine good_as (good_expr H ch x _ _ _ _ _ h) (fun q => by
        unfold quietNode at q
        rw [«check».«resumes».eq_def] at q
        simpa only [bind_pure] using q) (fun a ha => by
        rw [«check».«nodeAnswer».eq_def] at ha
        simpa only [bind_pure] using ha)
  | «TDecode» x y =>
    rw [shape] at h
    simp only [bind_pure] at h
    refine good_as (good_expr H ch x _ _ _ _ _ h) (fun q => by
        unfold quietNode at q
        rw [«check».«resumes».eq_def] at q
        simpa only [bind_pure] using q) (fun a ha => by
        rw [«check».«nodeAnswer».eq_def] at ha
        simpa only [bind_pure] using ha)
  | «TEncode» x y =>
    rw [shape] at h
    simp only [bind_pure] at h
    refine good_as (good_expr H ch x _ _ _ _ _ h) (fun q => by
        unfold quietNode at q
        rw [«check».«resumes».eq_def] at q
        simpa only [bind_pure] using q) (fun a ha => by
        rw [«check».«nodeAnswer».eq_def] at ha
        simpa only [bind_pure] using ha)
  | «TField» x y =>
    rw [shape] at h
    simp only [bind_pure] at h
    refine good_as (good_expr H ch x _ _ _ _ _ h) (fun q => by
        unfold quietNode at q
        rw [«check».«resumes».eq_def] at q
        simpa only [bind_pure] using q) (fun a ha => by
        rw [«check».«nodeAnswer».eq_def] at ha
        simpa only [bind_pure] using ha)
  | «TNot» x =>
    rw [shape] at h
    simp only [bind_pure] at h
    refine good_as (good_expr H ch x _ _ _ _ _ h) (fun q => by
        unfold quietNode at q
        rw [«check».«resumes».eq_def] at q
        simpa only [bind_pure] using q) (fun a ha => by
        rw [«check».«nodeAnswer».eq_def] at ha
        simpa only [bind_pure] using ha)
  | «TNegate» x =>
    rw [shape] at h
    simp only [bind_pure] at h
    refine good_as (good_expr H ch x _ _ _ _ _ h) (fun q => by
        unfold quietNode at q
        rw [«check».«resumes».eq_def] at q
        simpa only [bind_pure] using q) (fun a ha => by
        rw [«check».«nodeAnswer».eq_def] at ha
        simpa only [bind_pure] using ha)
  | «TLiteral» x =>
    rw [shape] at h
    simp only [bind_pure] at h
    refine good_as (good_expr H ch x _ _ _ _ _ h) (fun q => by
        unfold quietNode at q
        rw [«check».«resumes».eq_def] at q
        simpa only [bind_pure] using q) (fun a ha => by
        rw [«check».«nodeAnswer».eq_def] at ha
        simpa only [bind_pure] using ha)
  | «TBuiltin» x xs z =>
    rw [shape] at h
    simp only [bind_pure] at h
    refine good_as (values_good H ch xs (fun x hx => good_expr H ch x) _ _ _ _ _ h) (fun q => by
        unfold quietNode at q
        rw [«check».«resumes».eq_def] at q
        simpa only [bind_pure] using q) (fun a ha => by
        rw [«check».«nodeAnswer».eq_def] at ha
        simpa only [bind_pure] using ha)
  | «TDirect» x y xs z w =>
    rw [shape] at h
    simp only [bind_pure] at h
    refine good_as (values_good H ch xs (fun x hx => good_expr H ch x) _ _ _ _ _ h) (fun q => by
        unfold quietNode at q
        rw [«check».«resumes».eq_def] at q
        simpa only [bind_pure] using q) (fun a ha => by
        rw [«check».«nodeAnswer».eq_def] at ha
        simpa only [bind_pure] using ha)
  | «TPerform» x y z xs w =>
    rw [shape] at h
    simp only [bind_pure] at h
    refine good_as (values_good H ch xs (fun x hx => good_expr H ch x) _ _ _ _ _ h) (fun q => by
        unfold quietNode at q
        rw [«check».«resumes».eq_def] at q
        simpa only [bind_pure] using q) (fun a ha => by
        rw [«check».«nodeAnswer».eq_def] at ha
        simpa only [bind_pure] using ha)
  | «TConstruct» x xs =>
    rw [shape] at h
    simp only [bind_pure] at h
    refine good_as (values_good H ch xs (fun x hx => good_expr H ch x) _ _ _ _ _ h) (fun q => by
        unfold quietNode at q
        rw [«check».«resumes».eq_def] at q
        simpa only [bind_pure] using q) (fun a ha => by
        rw [«check».«nodeAnswer».eq_def] at ha
        simpa only [bind_pure] using ha)
  | «TResumeValue» _ =>
    rw [shape] at h
    simp only [bind_pure] at h
    cases pure_okE h
    refine ⟨fun q => ?_, fun _ => safe_goes, fun a _ => spec_of_safe safe_goes⟩
    unfold quietNode at q
    rw [«check».«resumes».eq_def] at q
    cases q
  | «TResume» argument =>
    rw [shape] at h
    simp only [bind_pure] at h
    obtain ⟨one, h1, h⟩ := then_ok h
    have part := option_good H ch argument (fun x hx => good_expr H ch x) _ _ _ _ _ h1
    try simp only [pure_bind] at h
    refine good_chain (q2 := some (.ok true)) (ans2 := pure .«Answered») (q1 := «check».«optionResumes» argument) part
      (by stays h one) (fun now e => ?_) (fun q => ?_) (fun a ha => ?_)
    · rw [e] at h; dsimp only at h
      cases pure_okE h
      exact ⟨fun q => (by cases q), fun _ => safe_goes, fun a _ => spec_of_safe safe_goes⟩
    · unfold quietNode at q
      rw [«check».«resumes».eq_def] at q
      cases q
    · rw [«check».«nodeAnswer».eq_def] at ha
      simp only [bind_pure] at ha
      obtain ⟨a1, e1, ha⟩ := then_ok ha
      rw [next_is] at ha
      exact ⟨a1, .«Answered», e1, fun _ => rfl, (lifted_ok ha |> fun x => by cases x; rfl)⟩
  | «TLambda» params body captured =>
    rw [shape] at h
    simp only [bind_pure] at h
    have quiet : quietNode (.«TLambda» params body captured) = some (.ok false) →
        «check».«bodyResumes» body = some (.ok false) := by
      intro q
      unfold quietNode at q
      rw [«check».«resumes».eq_def] at q
      simpa only [bind_pure] using q
    have answer : ∀ a, «check».«nodeAnswer» H (.«TLambda» params body captured) u = some (.ok a, u) →
        ∃ br, «check».«bodyResumes» body = some (.ok br) ∧ a = (if br then .«Answered» else .«Pending») := by
      intro a ha
      rw [«check».«nodeAnswer».eq_def] at ha
      simp only [bind_pure] at ha
      obtain ⟨br, hb, ha⟩ := then_ok ha
      have is := lifted_ok ha
      rw [«check».«answeredIf».eq_def] at is
      refine ⟨br, lifted_ok hb, ?_⟩
      cases br <;> (cases is; rfl)
    split at h
    · rename_i d
      simp only [pure_bind] at h
      cases pure_okE h
      refine ⟨fun _ => ?_, fun _ => safe_goes, fun a _ => spec_of_safe safe_goes⟩
      exact d.symm
    · rename_i d
      have d : done = false := by simpa using d
      obtain ⟨br, hb, h⟩ := then_ok h
      have res := lifted_ok hb
      simp only [pure_bind] at h
      cases pure_okE h
      refine ⟨fun q => ?_, fun x => ?_, fun a ha => ?_⟩
      · rw [quiet q] at res
        cases res
        exact d.symm
      · rw [d] at x; cases x
      · obtain ⟨br2, hb2, is⟩ := answer a ha
        rw [res] at hb2
        cases hb2
        subst is
        cases br
        · rw [d]; exact spec_still false
        · exact safe_goes
  | «TClosureCall» f xs z w =>
    rw [shape] at h
    simp only [bind_pure] at h
    have part := values_good H ch (f :: xs) (fun x hx => good_expr H ch x) _ _ _ _ _ h
    refine good_as part (fun q => ?_) (fun a ha => ?_)
    · unfold quietNode at q
      rw [«check».«resumes».eq_def] at q
      simp only [bind_pure] at q
      rw [«check».«anyResumes».eq_def]
      simpa only [bind_pure] using q
    · rw [«check».«nodeAnswer».eq_def] at ha
      rw [«check».«inTurn».eq_def]
      simpa only [bind_pure] using ha
  | «TIndex» x y =>
    rw [shape] at h
    simp only [bind_pure] at h
    have part := values_good H ch [x, y] (fun z hz => good_expr H ch z) _ _ _ _ _ h
    refine good_as part (fun q => ?_) (fun a ha => ?_)
    · unfold quietNode at q
      rw [«check».«resumes».eq_def] at q
      simp only [bind_pure] at q
      obtain ⟨one, two⟩ := or_no q
      rw [«check».«anyResumes».eq_def]
      simp only [bind_pure, one, ok_bind]
      rw [«check».«anyResumes».eq_def]
      simp only [bind_pure, two, ok_bind]
      rw [«check».«anyResumes».eq_def]; rfl
    · rw [«check».«nodeAnswer».eq_def] at ha
      simp only [bind_pure] at ha
      obtain ⟨a1, e1, ha⟩ := then_ok ha
      obtain ⟨a2, e2, ha⟩ := then_ok ha
      rw [next_is] at ha
      have is := lifted_ok ha
      cases is
      have := inTurn_run H x [y] a1 _ e1 (inTurn_run H y [] a2 _ e2 (inTurn_empty H))
      rwa [seq_pending] at this
  | «TListValue» items =>
    rw [shape] at h
    simp only [bind_pure] at h
    rw [itemExpr_is, map_lift, pure_bind] at h
    have part := values_good H ch (items.map itemValue) (fun z hz => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hz
      exact good_expr H ch (itemValue f)) _ _ _ _ _ h
    refine good_as part (fun q => itemsResume_is items ?_) (fun a ha => items_answer H items a ?_)
    · unfold quietNode at q
      rw [«check».«resumes».eq_def] at q
      simp only [bind_pure] at q
      exact q
    · rw [«check».«nodeAnswer».eq_def] at ha
      simp only [bind_pure] at ha
      exact ha
  | «TRecordValue» spread values names =>
    rw [shape] at h
    simp only [bind_pure] at h
    obtain ⟨one, h1, h⟩ := then_ok h
    have part := option_good H ch spread (fun x hx => good_expr H ch x) _ _ _ _ _ h1
    try simp only [pure_bind] at h
    have quiet : quietNode (.«TRecordValue» spread values names) = some (.ok false) →
        «check».«optionResumes» spread = some (.ok false) ∧
          «check».«anyResumes» (values.map fieldValue) = some (.ok false) := by
      intro q
      unfold quietNode at q
      rw [«check».«resumes».eq_def] at q
      simp only [bind_pure] at q
      obtain ⟨x, y⟩ := or_no q
      exact ⟨x, valuesResume_is _ y⟩
    refine good_chain (q2 := «check».«anyResumes» (values.map fieldValue))
      (ans2 := «check».«inTurn» H (values.map fieldValue)) part (by stays h one) (fun now e => ?_) quiet (fun a ha => ?_)
    · rw [e] at h; simp only at h
      rw [fieldExpr_is, map_lift, pure_bind] at h
      exact values_good H ch (values.map fieldValue) (fun z hz => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hz
        exact good_expr H ch (fieldValue f)) _ _ _ _ _ h
    · rw [«check».«nodeAnswer».eq_def] at ha
      simp only [bind_pure] at ha
      obtain ⟨a1, e1, ha⟩ := then_ok ha
      obtain ⟨a2, e2, ha⟩ := then_ok ha
      rw [next_is] at ha
      have is := lifted_ok ha
      cases is
      exact ⟨a1, a2, e1, fun _ => values_answer H values a2 e2, rfl⟩
  | «TLetIn» bindings result =>
    rw [shape] at h
    simp only [bind_pure] at h
    rw [fieldExpr_is, map_lift, pure_bind] at h
    obtain ⟨one, h1, h⟩ := then_ok h
    have part := values_good H ch (bindings.map fieldValue) (fun z hz => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hz
      exact good_expr H ch (fieldValue f)) _ _ _ _ _ h1
    try simp only [pure_bind] at h
    refine good_chain (q2 := «check».«resumes» result) (ans2 := «check».«exprAnswer» H result) part
      (by stays h one) (fun now e => ?_) (fun q => ?_) (fun a ha => ?_)
    · rw [e] at h; simp only at h
      exact good_expr H ch result _ _ _ _ _ h
    · unfold quietNode at q
      rw [«check».«resumes».eq_def] at q
      simp only [bind_pure] at q
      obtain ⟨x, y⟩ := or_no q
      exact ⟨valuesResume_is _ x, y⟩
    · rw [«check».«nodeAnswer».eq_def] at ha
      simp only [bind_pure] at ha
      obtain ⟨a1, e1, ha⟩ := then_ok ha
      obtain ⟨a2, e2, ha⟩ := then_ok ha
      rw [next_is] at ha
      have is := lifted_ok ha
      cases is
      exact ⟨a1, a2, values_answer H bindings a1 e1, fun _ => e2, rfl⟩
  | «TMatch» subject arms =>
    rw [shape] at h
    simp only [bind_pure] at h
    obtain ⟨one, h1, h⟩ := then_ok h
    have part := good_expr H ch subject _ _ _ _ _ h1
    try simp only [pure_bind] at h
    refine good_chain (q2 := «check».«armsResume» arms) (ans2 := «check».«armsAnswer» H arms) part
      (by stays h one) (fun now e => ?_) (fun q => ?_) (fun a ha => ?_)
    · rw [e] at h; simp only at h
      exact arm_good H ch arms (fun arm ham => good_body H ch (armBody arm)) _ _ _ _ _ h
    · unfold quietNode at q
      rw [«check».«resumes».eq_def] at q
      simp only [bind_pure] at q
      exact or_no q
    · rw [«check».«nodeAnswer».eq_def] at ha
      simp only [bind_pure] at ha
      obtain ⟨a1, e1, ha⟩ := then_ok ha
      obtain ⟨a2, e2, ha⟩ := then_ok ha
      rw [next_is] at ha
      have is := lifted_ok ha
      cases is
      exact ⟨a1, a2, e1, fun _ => e2, rfl⟩
  | «TChoose» condition yes no =>
    rw [shape] at h
    simp only [bind_pure] at h
    obtain ⟨one, h1, h⟩ := then_ok h
    have part := good_expr H ch condition _ _ _ _ _ h1
    try simp only [pure_bind] at h
    have quiet : quietNode (.«TChoose» condition yes no) = some (.ok false) →
        «check».«resumes» condition = some (.ok false) ∧ «check».«resumes» yes = some (.ok false) ∧
          «check».«resumes» no = some (.ok false) := by
      intro q
      unfold quietNode at q
      rw [«check».«resumes».eq_def] at q
      simp only [bind_pure] at q
      obtain ⟨x, y⟩ := or_no q
      obtain ⟨y1, y2⟩ := or_no y
      exact ⟨x, y1, y2⟩
    refine good_chain (q := quietNode (.«TChoose» condition yes no)) (q2 := quietNode (.«TChoose» condition yes no))
      (ans2 := bothOf («check».«exprAnswer» H yes) («check».«exprAnswer» H no)) part (by stays h one)
      (fun now e => ?_) (fun q => ⟨(quiet q).1, q⟩) (fun a ha => ?_)
    · rw [e] at h; simp only at h
      obtain ⟨chosen, _, h⟩ := then_ok h
      try simp only [pure_bind] at h
      split at h
      · obtain ⟨next, _, h⟩ := then_ok h
        exact both_via (good_expr H ch yes _ _ _ _ _ h) (fun q => (quiet q).2.1)
      · obtain ⟨next, _, h⟩ := then_ok h
        exact via_both (good_expr H ch no _ _ _ _ _ h) (fun q => (quiet q).2.2)
    · rw [«check».«nodeAnswer».eq_def] at ha
      simp only [bind_pure] at ha
      obtain ⟨a1, e1, ha⟩ := then_ok ha
      obtain ⟨a2, e2, ha⟩ := then_ok ha
      obtain ⟨a3, e3, ha⟩ := then_ok ha
      obtain ⟨b, eb, ha⟩ := then_ok ha
      rw [together_is] at eb
      have eb := lifted_ok eb
      cases eb
      rw [next_is] at ha
      have is := lifted_ok ha
      cases is
      refine ⟨a1, bothAns a2 a3, e1, fun _ => ?_, rfl⟩
      unfold bothOf
      rw [bind_run, e2]
      change (_ >>= _ : E S Er Ans) u = _
      rw [bind_run, e3]; rfl
  | «TBinary» operator left right kind =>
    rw [shape] at h
    simp only [bind_pure] at h
    obtain ⟨one, h1, h⟩ := then_ok h
    have part := good_expr H ch left _ _ _ _ _ h1
    try simp only [pure_bind] at h
    have quiet : quietNode (.«TBinary» operator left right kind) = some (.ok false) →
        «check».«resumes» left = some (.ok false) ∧ «check».«resumes» right = some (.ok false) := by
      intro q
      unfold quietNode at q
      rw [«check».«resumes».eq_def] at q
      simp only [bind_pure] at q
      exact or_no q
    refine good_chain (q := quietNode (.«TBinary» operator left right kind))
      (q2 := quietNode (.«TBinary» operator left right kind))
      (ans2 := if (operator == text "&&" || operator == text "||") = true
        then bothOf («check».«exprAnswer» H right) (pure .«Pending») else «check».«exprAnswer» H right)
      part (by stays h one) (fun now e => ?_) (fun q => ⟨(quiet q).1, q⟩) (fun a ha => ?_)
    · rw [e] at h; dsimp only at h
      -- the right side is not run: only where the operator may skip it
      have skipped : (operator == text "&&" || operator == text "||") = true → ∀ next : Int,
          (pure («record at end».mk next («claims».«End».«Goes» now)) : E S Er Run) u = some (.ok r, u) →
          Good now r.«end» (quietNode (.«TBinary» operator left right kind))
            (if (operator == text "&&" || operator == text "||") = true
              then bothOf («check».«exprAnswer» H right) (pure .«Pending») else «check».«exprAnswer» H right) := by
        intro short next h
        cases pure_okE h
        rw [ite_eq_left short]
        refine ⟨fun _ => rfl, still_mono now, fun c hc => ?_⟩
        obtain ⟨a, b, _, h2, is⟩ := bothOf_ok hc
        cases pure_okE h2
        rw [is]
        exact both_right (spec_still now)
      have runs : ∀ next : Int, «claims».«runExpr» H right now ch next u = some (.ok r, u) →
          Good now r.«end» (quietNode (.«TBinary» operator left right kind))
            (if (operator == text "&&" || operator == text "||") = true
              then bothOf («check».«exprAnswer» H right) (pure .«Pending») else «check».«exprAnswer» H right) := by
        intro next h
        have part := good_expr H ch right _ _ _ _ _ h
        split
        · exact both_via part (fun q => (quiet q).2)
        · exact good_as part (fun q => (quiet q).2) (fun _ h => h)
      by_cases both : (operator == text "&&") = true
      · have short : (operator == text "&&" || operator == text "||") = true := by rw [both]; rfl
        simp only [both, ↓reduceIte, pure_bind] at h
        obtain ⟨chosen, _, h⟩ := then_ok h
        try simp only [pure_bind] at h
        split at h
        · obtain ⟨next, _, h⟩ := then_ok h
          try simp only [pure_bind, bind_pure] at h
          exact skipped short next h
        · obtain ⟨next, _, h⟩ := then_ok h
          try simp only [bind_pure] at h
          exact runs next h
      · simp only [both, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
        by_cases either : (operator == text "||") = true
        · have short : (operator == text "&&" || operator == text "||") = true := by
            rw [either, Bool.or_true]
          simp only [either, ↓reduceIte, pure_bind] at h
          obtain ⟨chosen, _, h⟩ := then_ok h
          try simp only [pure_bind] at h
          split at h
          · obtain ⟨next, _, h⟩ := then_ok h
            try simp only [pure_bind, bind_pure] at h
            exact skipped short next h
          · obtain ⟨next, _, h⟩ := then_ok h
            try simp only [bind_pure] at h
            exact runs next h
        · simp only [either, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
          obtain ⟨next, _, h⟩ := then_ok h
          try simp only [bind_pure] at h
          exact runs next h
    · rw [«check».«nodeAnswer».eq_def] at ha
      simp only [bind_pure] at ha
      obtain ⟨a1, e1, ha⟩ := then_ok ha
      refine ⟨a1, ?_⟩
      by_cases both : (operator == text "&&") = true
      · have short : (operator == text "&&" || operator == text "||") = true := by rw [both]; rfl
        simp only [both, ↓reduceIte, pure_bind] at ha
        obtain ⟨a2, e2, ha⟩ := then_ok ha
        obtain ⟨b, eb, ha⟩ := then_ok ha
        rw [together_is] at eb
        have eb := lifted_ok eb
        cases eb
        rw [next_is] at ha
        have is := lifted_ok ha
        cases is
        refine ⟨bothAns a2 .«Pending», e1, fun _ => ?_, rfl⟩
        rw [ite_eq_left short]
        unfold bothOf
        rw [bind_run, e2]; rfl
      · simp only [both, Bool.false_eq_true, ↓reduceIte, pure_bind] at ha
        by_cases either : (operator == text "||") = true
        · have short : (operator == text "&&" || operator == text "||") = true := by
            rw [either, Bool.or_true]
          simp only [either, ↓reduceIte, pure_bind] at ha
          obtain ⟨a2, e2, ha⟩ := then_ok ha
          obtain ⟨b, eb, ha⟩ := then_ok ha
          rw [together_is] at eb
          have eb := lifted_ok eb
          cases eb
          rw [next_is] at ha
          have is := lifted_ok ha
          cases is
          refine ⟨bothAns a2 .«Pending», e1, fun _ => ?_, rfl⟩
          rw [ite_eq_left short]
          unfold bothOf
          rw [bind_run, e2]; rfl
        · have long : ¬(operator == text "&&" || operator == text "||") = true := by
            simp [Bool.or_eq_true, both, either]
          simp only [either, Bool.false_eq_true, ↓reduceIte, pure_bind] at ha
          obtain ⟨a2, e2, ha⟩ := then_ok ha
          rw [next_is] at ha
          have is := lifted_ok ha
          cases is
          refine ⟨a2, e1, fun _ => ?_, rfl⟩
          rw [ite_eq_right long]
          exact e2
termination_by sizeOf node
decreasing_by
  all_goals try subst shape
  all_goals try subst hx
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hz; rcases hz with rfl | rfl)
  all_goals simp_wf
  all_goals try have := List.sizeOf_lt_of_mem hz
  all_goals try have := List.sizeOf_lt_of_mem hf
  all_goals try have := List.sizeOf_lt_of_mem hx
  all_goals try have := List.sizeOf_lt_of_mem ham
  all_goals try have := field_smaller f
  all_goals try have := item_smaller f
  all_goals try have := arm_smaller arm
  all_goals try simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, Option.some.sizeOf_spec] at *
  all_goals omega

end

/-- Where the check accepts a body, no run of it leaves without answering. -/
theorem Proof.«claims».«acceptedClausesAnswer».holds : Claim.«claims».«acceptedClausesAnswer».holds := by
  intro body choices h
  unfold «claims».«acceptedClausesAnswer» at h
  obtain ⟨t, h⟩ := run_handled _ _ _ h
  obtain ⟨accepted, ha, h⟩ := then_ok h
  cases accepted
  · simp only [Bool.not_false, ↓reduceIte] at h
    cases pure_okE h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  obtain ⟨one, h1, h⟩ := then_ok h
  have part := good_body _ choices body _ _ _ _ _ h1
  rw [«check».«alwaysAnswers».eq_def] at ha
  try simp only [bind_pure] at ha
  obtain ⟨answer, hb, ha⟩ := then_ok ha
  have is := lifted_ok ha
  rw [«check».«isAnswered».eq_def] at is
  have : answer = .«Answered» := by
    revert is; cases answer <;> intro x <;> first | rfl | cases x
  subst this
  have safe : Safe one.«end» := part.2.2 _ hb
  try simp only [pure_bind] at h
  cases e : one.«end» with
  | «Goes» f =>
    rw [e] at h safe; dsimp only at h
    cases pure_okE h
    exact safe.1 rfl
  | «Left» f =>
    rw [e] at h safe; dsimp only at h
    cases pure_okE h
    exact safe.2 rfl
  | «Stopped» =>
    rw [e] at h; dsimp only at h
    cases pure_okE h
