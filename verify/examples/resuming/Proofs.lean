import Model
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Trellis

/-!
Where `endsByResuming` accepts a body, no run of it does anything with what
`resume` gives but hand it back, and `resume` is never kept.

First, a part that nowhere resumes comes to a run that never has what `resume`
gives (`clean_*`). Then each part the check accepts is fine to have what follows
it (`fine_*`).
-/

abbrev S := Unit × Unit
abbrev Er := Empty ⊕ Empty
abbrev H0 := «types».«Types».Ops S Er
abbrev End := «claims».«End»
abbrev Run := «record at end» Int «claims».«End»
abbrev Ex := «typed».«TExpr»

def u : S := ((), ())

/-! ## Reading what a computation gave -/

theorem then_any {σ ε α β : Type} {x : E σ ε α} {f : α → E σ ε β} {s t : σ} {b : β}
    (h : (x >>= f) s = some (.ok b, t)) : ∃ a w, x s = some (.ok a, w) ∧ f a w = some (.ok b, t) := by
  rw [bind_run] at h
  cases e : x s with
  | none => rw [e] at h; cases h
  | some q =>
    obtain ⟨r, w⟩ := q
    rw [e] at h
    cases r with
    | error _ => cases h
    | ok a => exact ⟨a, w, rfl, h⟩

theorem then_ok {ε α β : Type} {x : E S ε α} {f : α → E S ε β} {s t : S} {b : β}
    (h : (x >>= f) s = some (.ok b, t)) : ∃ a, x u = some (.ok a, u) ∧ f a u = some (.ok b, u) := by
  obtain ⟨a, w, h1, h2⟩ := then_any h
  exact ⟨a, h1, h2⟩

theorem pure_okE {σ ε α : Type} {a b : α} {s t : σ} (h : (pure a : E σ ε α) s = some (.ok b, t)) : a = b := by
  cases h; rfl

theorem lifted_ok {σ ε α : Type} {x : M α} {a : α} {s t : σ}
    (h : (liftM x : E σ ε α) s = some (.ok a, t)) : x = some (.ok a) := by
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r => cases r <;> cases h <;> rfl

theorem stops {σ ε α : Type} {x : E σ ε Empty} {s t : σ} {a : α}
    (h : (stopped x : E σ ε α) s = some (.ok a, t)) : False := by
  unfold stopped at h
  obtain ⟨e, _, _, _⟩ := then_any h
  exact nomatch e

theorem index_mem {α : Type} {list : List α} {at' : Int} {v : α} (h : Trellis.index list at' = some (.ok v)) :
    v ∈ list := by
  unfold Trellis.index at h
  split at h
  · cases h
  · cases got : list[at'.toNat]? with
    | some w => rw [got] at h; cases h; exact List.mem_of_getElem? got
    | none => rw [got] at h; cases h

theorem index_drop {α : Type} {list : List α} {at' : Int} {v : α} (h : Trellis.index list at' = some (.ok v)) :
    list.drop at'.toNat = v :: list.drop (at'.toNat + 1) ∧ 0 ≤ at' ∧ at'.toNat < list.length := by
  unfold Trellis.index at h
  split at h
  · cases h
  · cases got : list[at'.toNat]? with
    | some w =>
      rw [got] at h; cases h
      obtain ⟨lt, is⟩ := List.getElem?_eq_some_iff.mp got
      exact ⟨by rw [List.drop_eq_getElem_cons lt, is], by omega, lt⟩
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

def fieldValue : «typed».«TFieldValue» → Ex
  | .«TFieldValue» _ v => v

def itemValue : «typed».«TItem» → Ex
  | .«TItem» _ v => v

theorem fieldExpr_is : «claims».«fieldExpr» = fun f => pure (fieldValue f) := by
  funext f; cases f; rfl

theorem itemExpr_is : «claims».«itemExpr» = fun f => pure (itemValue f) := by
  funext f; cases f; rfl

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

/-! ## `resume` in the parts of a term that never resumes -/

theorem or_no {x y : M Bool}
    (h : (x >>= fun b => if b = true then pure true else y) = some (.ok false)) :
    x = some (.ok false) ∧ y = some (.ok false) := by
  obtain ⟨b, hx, rest⟩ := (bind_ok _ _ _).mp h
  cases b
  · exact ⟨hx, rest⟩
  · cases rest

theorem anyResumes_cons (x : Ex) (xs : List Ex) (h : «check».«anyResumes» (x :: xs) = some (.ok false)) :
    «check».«resumes» x = some (.ok false) ∧ «check».«anyResumes» xs = some (.ok false) := by
  rw [«check».«anyResumes».eq_def] at h
  simp only [bind_pure] at h
  exact or_no h

theorem anyResumes_all (xs : List Ex) (h : «check».«anyResumes» xs = some (.ok false)) :
    ∀ x ∈ xs, «check».«resumes» x = some (.ok false) := by
  induction xs with
  | nil => intro x m; cases m
  | cons f rest ih =>
    obtain ⟨a, b⟩ := anyResumes_cons _ _ h
    intro x m
    cases m with
    | head => exact a
    | tail _ m => exact ih b x m

theorem valuesResume_all (fs : List «typed».«TFieldValue») (h : «check».«valuesResume» fs = some (.ok false)) :
    ∀ x ∈ fs.map fieldValue, «check».«resumes» x = some (.ok false) := by
  induction fs with
  | nil => intro x m; cases m
  | cons f rest ih =>
    obtain ⟨name, v⟩ := f
    rw [«check».«valuesResume».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨a, b⟩ := or_no h
    intro x m
    cases m with
    | head => exact a
    | tail _ m => exact ih b x m

theorem itemsResume_all (is : List «typed».«TItem») (h : «check».«itemsResume» is = some (.ok false)) :
    ∀ x ∈ is.map itemValue, «check».«resumes» x = some (.ok false) := by
  induction is with
  | nil => intro x m; cases m
  | cons f rest ih =>
    obtain ⟨sp, v⟩ := f
    rw [«check».«itemsResume».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨a, b⟩ := or_no h
    intro x m
    cases m with
    | head => exact a
    | tail _ m => exact ih b x m

def armBody : «typed».«TArm» → «typed».«TBody»
  | .«TArm» _ _ b => b

theorem armsResume_all (arms : List «typed».«TArm») (h : «check».«armsResume» arms = some (.ok false)) :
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

theorem statementsResume_all (xs : List «typed».«TStmt») (h : «check».«statementsResume» xs = some (.ok false)) :
    ∀ x ∈ xs, «check».«statementResumes» x = some (.ok false) := by
  induction xs with
  | nil => intro x m; cases m
  | cons f rest ih =>
    rw [«check».«statementsResume».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨a, b⟩ := or_no h
    intro x m
    cases m with
    | head => exact a
    | tail _ m => exact ih b x m

/-! ## How a run may end -/

/-- What a run that nowhere calls or keeps `resume` comes to. -/
def Clean (e : End) : Prop := e = .«Goes» false ∨ e = .«Left» false ∨ e = .«Stopped»

/-- What an accepted part comes to. Where more is done after it, `flag` is false. -/
def Fine (flag : Bool) (e : End) : Prop := e ≠ .«Wrong» ∧ (flag = false → e ≠ .«Goes» true)

theorem clean_stopped : Clean .«Stopped» := .inr (.inr rfl)
theorem clean_goes : Clean (.«Goes» false) := .inl rfl

theorem fine_clean {flag : Bool} {e : End} (h : Clean e) : Fine flag e := by
  rcases h with h | h | h <;> subst h <;> refine ⟨?_, fun _ => ?_⟩ <;> intro x <;> cases x

theorem fine_stopped (flag : Bool) : Fine flag .«Stopped» := fine_clean clean_stopped

theorem fine_weaken {flag : Bool} {e : End} (h : Fine false e) : Fine flag e :=
  ⟨h.1, fun _ => h.2 rfl⟩

theorem fine_true {flag : Bool} {e : End} (h : Fine flag e) : Fine true e :=
  ⟨h.1, fun x => by cases x⟩

/-- A part that is used and fine to be followed is passed on as it is. -/
theorem used_ok {r r' : Run} {s t : S} (fine : Fine false r.«end»)
    (h : (liftM («claims».«used» r) : E S Er Run) s = some (.ok r', t)) : r' = r := by
  have h := lifted_ok h
  unfold «claims».«used» at h
  obtain ⟨at', e⟩ := r
  cases e with
  | «Goes» f =>
    cases f
    · simp only [bind_pure] at h; cases h; rfl
    · exact absurd rfl (fine.2 rfl)
  | «Left» f => cases h; rfl
  | «Stopped» => cases h; rfl
  | «Wrong» => cases h; rfl

/-! ## Parts that nowhere resume -/

abbrev ExprClean (H : H0) (ch : List Int) (x : Ex) : Prop :=
  ∀ k s t r, «check».«resumes» x = some (.ok false) →
    «claims».«runExpr» H x ch k s = some (.ok r, t) → Clean r.«end»

abbrev BodyClean (H : H0) (ch : List Int) (x : «typed».«TBody») : Prop :=
  ∀ k s t r, «check».«bodyResumes» x = some (.ok false) →
    «claims».«runBody» H x ch k s = some (.ok r, t) → Clean r.«end»

abbrev StmtClean (H : H0) (ch : List Int) (x : «typed».«TStmt») : Prop :=
  ∀ k s t r, «check».«statementResumes» x = some (.ok false) →
    «claims».«runStatement» H x ch k s = some (.ok r, t) → Clean r.«end»

theorem clean_false {e : End} (h : Clean e) : Fine false e := fine_clean h

/-- After a clean part: the run goes on from `Goes false`, or ends as it did. -/
theorem after_clean {r r' : Run} {k : Run → E S Er Run} {s t : S} (c : Clean r.«end»)
    (h : (match r.«end» with
        | .«Goes» _ => k r
        | .«Left» _ => pure r
        | .«Stopped» => pure r
        | .«Wrong» => pure r) s = some (.ok r', t))
    (on : k r s = some (.ok r', t) → Clean r'.«end») : Clean r'.«end» := by
  rcases c with c | c | c <;> rw [c] at h <;> simp only at h
  · exact on h
  · cases pure_okE h; exact .inr (.inl c)
  · cases pure_okE h; exact .inr (.inr c)

theorem all_clean (H : H0) (values : List Ex) (ch : List Int)
    (each : ∀ x ∈ values, ExprClean H ch x) (no : ∀ x ∈ values, «check».«resumes» x = some (.ok false)) :
    ∀ (n : Nat) (start : Int) (k : Int) (s t : S) (r : Run), values.length - start.toNat = n →
      0 ≤ start → «claims».«runAll» H values start ch k s = some (.ok r, t) → Clean r.«end» := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro start k s t r hn nonneg h
    rw [«claims».«runAll».eq_def] at h
    simp only [show ¬start < 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
    by_cases past : start ≥ Trellis.length values
    · simp only [past, decide_true, ↓reduceIte] at h
      cases pure_okE h
      exact clean_goes
    · simp only [past, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
      obtain ⟨x, hx, h⟩ := then_ok h
      have at' := lifted_ok hx
      obtain ⟨_, _, lt⟩ := index_drop at'
      have mem := index_mem at'
      obtain ⟨one, h1, h⟩ := then_ok h
      have first := each x mem _ _ _ _ (no x mem) h1
      obtain ⟨one', h2, h⟩ := then_ok h
      cases used_ok (clean_false first) h2
      refine after_clean (k := fun r => liftM (add start 1) >>= fun next => «claims».«runAll» H values next ch r.«at»)
        first h (fun h => ?_)
      obtain ⟨next, hnext, h⟩ := then_ok h
      have nextIs := add_ok (lifted_ok hnext)
      exact ih (values.length - next.toNat) (by omega) next _ _ _ r rfl (by omega) h

theorem list_clean (H : H0) (values : List Ex) (ch : List Int)
    (each : ∀ x ∈ values, ExprClean H ch x) (no : ∀ x ∈ values, «check».«resumes» x = some (.ok false))
    (k : Int) (s t : S) (r : Run) (h : «claims».«runAll» H values 0 ch k s = some (.ok r, t)) : Clean r.«end» :=
  all_clean H values ch each no _ 0 k s t r rfl (by omega) h

theorem option_clean (H : H0) (ch : List Int) (v : Option Ex) (each : ∀ x, v = some x → ExprClean H ch x)
    (no : «check».«optionResumes» v = some (.ok false)) (k : Int) (s t : S) (r : Run)
    (h : «claims».«runOption» H v ch k s = some (.ok r, t)) : Clean r.«end» := by
  rw [«claims».«runOption».eq_def] at h
  cases v with
  | none =>
    simp only [bind_pure] at h
    cases pure_okE h
    exact clean_goes
  | some x =>
    simp only [bind_pure] at h
    exact each x rfl _ _ _ _ (optionResumes_some x no) h

theorem arm_run (H : H0) (ch : List Int) (arms : List «typed».«TArm») (P : End → Prop)
    (stopped : P .«Stopped»)
    (each : ∀ arm ∈ arms, ∀ k s t r, «claims».«runBody» H (armBody arm) ch k s = some (.ok r, t) → P r.«end»)
    (k : Int) (s t : S) (r : Run)
    (h : «claims».«runArm» H arms ch k s = some (.ok r, t)) : P r.«end» := by
  rw [«claims».«runArm».eq_def] at h
  by_cases none : (Trellis.length arms == 0) = true
  · simp only [none, ↓reduceIte] at h
    cases pure_okE h
    exact stopped
  · simp only [none, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
    have taken : ∀ i : Int, ((liftM (Trellis.index arms i) : E S Er _) >>= fun arm =>
        match arm with
          | .«TArm» _ _ body => do
            let next ← (liftM (add k 1) : E S Er _)
            «claims».«runBody» H body ch next) u = some (.ok r, u) → P r.«end» := by
      intro i h
      obtain ⟨arm, ha, h⟩ := then_ok h
      have mem := index_mem (lifted_ok ha)
      obtain ⟨l, p, body⟩ := arm
      simp only at h
      obtain ⟨next, _, h⟩ := then_ok h
      exact each _ mem _ _ _ _ h
    obtain ⟨chosen, _, h⟩ := then_ok h
    split at h
    · split at h
      · exact taken _ h
      · exact taken _ h
    · exact taken _ h

theorem statements_clean (H : H0) (statements : List «typed».«TStmt») (ch : List Int)
    (each : ∀ x ∈ statements, StmtClean H ch x)
    (no : ∀ x ∈ statements, «check».«statementResumes» x = some (.ok false)) :
    ∀ (n : Nat) (start : Int) (k : Int) (s t : S) (r : Run), statements.length - start.toNat = n →
      0 ≤ start → «claims».«runStatements» H statements start ch k s = some (.ok r, t) → Clean r.«end» := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro start k s t r hn nonneg h
    rw [«claims».«runStatements».eq_def] at h
    simp only [show ¬start < 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
    by_cases past : start ≥ Trellis.length statements
    · simp only [past, decide_true, ↓reduceIte] at h
      cases pure_okE h
      exact clean_goes
    · simp only [past, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
      obtain ⟨x, hx, h⟩ := then_ok h
      have at' := lifted_ok hx
      obtain ⟨_, _, lt⟩ := index_drop at'
      have mem := index_mem at'
      obtain ⟨one, h1, h⟩ := then_ok h
      have first := each x mem _ _ _ _ (no x mem) h1
      obtain ⟨after, _, h⟩ := then_ok h
      split at h
      · cases pure_okE h; exact first
      · try simp only [pure_bind] at h
        obtain ⟨one', h2, h⟩ := then_ok h
        cases used_ok (clean_false first) h2
        refine after_clean (k := fun r => liftM (add start 1) >>= fun next => «claims».«runStatements» H statements next ch r.«at»)
          first h (fun h => ?_)
        obtain ⟨next, hnext, h⟩ := then_ok h
        have nextIs := add_ok (lifted_ok hnext)
        exact ih (statements.length - next.toNat) (by omega) next _ _ _ r rfl (by omega) h

theorem arm_smaller (a : «typed».«TArm») : sizeOf (armBody a) < sizeOf a := by
  cases a; simp [armBody] <;> omega

theorem field_smaller (f : «typed».«TFieldValue») : sizeOf (fieldValue f) < sizeOf f := by
  cases f; simp [fieldValue] <;> omega

theorem item_smaller (f : «typed».«TItem») : sizeOf (itemValue f) < sizeOf f := by
  cases f; simp [itemValue] <;> omega

/-- A part that is used and clean is passed on as it is. -/
theorem used_clean (H : H0) {r r' : Run} {s t : S} (c : Clean r.«end»)
    (h : (liftM («claims».«used» r) : E S Er Run) s = some (.ok r', t)) : r' = r :=
  used_ok (clean_false c) h

def quietNode (node : «typed».«TNode») : M Bool :=
  «check».«resumes» (.«TExpr» 0 (.«TVar» 0) none node)

theorem quiet_expr (l : Int) (k : «shapes».«Type») (c : Option «typed».«Coercion») (node : «typed».«TNode») :
    «check».«resumes» (.«TExpr» l k c node) = quietNode node := by
  unfold quietNode
  rw [«check».«resumes».eq_def, «check».«resumes».eq_def (.«TExpr» 0 _ _ _)]

/-- What `runExpr` does with a run of a node leaves a clean one clean. -/
theorem after_clean_expr (H : H0) {kind : «shapes».«Type»} {one r : Run} {s t : S} (c : Clean one.«end»)
    (h : (match one.«end» with
        | .«Goes» _ => (do
            let never ← «types».«isNever» H kind
            if never = true then pure { «at» := one.«at», «end» := .«Stopped» } else pure one : E S Er Run)
        | .«Left» _ => pure one
        | .«Stopped» => pure one
        | .«Wrong» => pure one) s = some (.ok r, t)) : Clean r.«end» := by
  rcases c with c | c | c <;> rw [c] at h <;> simp only at h
  · obtain ⟨never, _, h⟩ := then_ok h
    split at h
    · cases pure_okE h; exact clean_stopped
    · cases pure_okE h; exact .inl c
  · cases pure_okE h; exact .inr (.inl c)
  · cases pure_okE h; exact .inr (.inr c)

theorem fields_smaller (fs : List «typed».«TFieldValue») : ∀ x ∈ fs.map fieldValue, sizeOf x < sizeOf fs := by
  intro x m
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp m
  have := field_smaller f
  have := List.sizeOf_lt_of_mem hf
  omega

theorem items_smaller (fs : List «typed».«TItem») : ∀ x ∈ fs.map itemValue, sizeOf x < sizeOf fs := by
  intro x m
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp m
  have := item_smaller f
  have := List.sizeOf_lt_of_mem hf
  omega

mutual

theorem clean_expr (H : H0) (ch : List Int) : (e : Ex) → ExprClean H ch e
  | .«TExpr» line kind coercion node => by
    intro k s t r no h
    rw [«claims».«runExpr».eq_def] at h
    simp only [bind_pure] at h
    obtain ⟨one, h1, h⟩ := then_ok h
    rw [quiet_expr] at no
    have part := clean_node H ch node k _ _ _ no h1
    simp only [pure_bind] at h
    exact after_clean_expr H part h
termination_by x => sizeOf x

theorem clean_body (H : H0) (ch : List Int) (body : «typed».«TBody») : BodyClean H ch body := by
  intro k s t r no h
  rw [«claims».«runBody».eq_def] at h
  rw [«check».«bodyResumes».eq_def] at no
  cases body with
  | «TExprBody» e =>
    simp only [bind_pure] at h no
    exact clean_expr H ch e _ _ _ _ no h
  | «TBlockBody» code =>
    simp only [bind_pure] at h no
    exact clean_block H ch code _ _ _ _ no h
termination_by sizeOf body

theorem clean_block (H : H0) (ch : List Int) : (code : «typed».«TBlock») →
    ∀ k s t r, «check».«blockResumes» code = some (.ok false) →
      «claims».«runBlock» H code ch k s = some (.ok r, t) → Clean r.«end»
  | .«TBlock» line statements returns => by
    intro k s t r no h
    rw [«claims».«runBlock».eq_def] at h
    rw [«check».«blockResumes».eq_def] at no
    simp only [bind_pure] at h no
    exact statements_clean H statements ch (fun x hx => clean_stmt H ch x)
      (statementsResume_all _ no) _ 0 k _ _ r rfl (by omega) h
termination_by x => sizeOf x
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hx; omega

theorem clean_else (H : H0) (ch : List Int) (otherwise : «typed».«TElse») :
    ∀ k s t r, «check».«elseResumes» otherwise = some (.ok false) →
      «claims».«runElse» H otherwise ch k s = some (.ok r, t) → Clean r.«end» := by
  intro k s t r no h
  rw [«claims».«runElse».eq_def] at h
  rw [«check».«elseResumes».eq_def] at no
  cases shapeO : otherwise with
  | «TNoElse» =>
    rw [shapeO] at h no
    simp only [bind_pure] at h
    cases pure_okE h
    exact clean_goes
  | «TElseIf» nested =>
    rw [shapeO] at h no
    simp only [bind_pure] at h no
    cases shape : nested with
    | «TIf» a b c d =>
      rw [shape] at h no
      simp only [bind_pure] at h
      exact clean_stmt H ch (.«TIf» a b c d) _ _ _ _ no h
    | _ =>
      rw [shape] at h
      try simp only [bind_pure] at h
      cases pure_okE h; exact clean_stopped
  | «TElseBlock» code =>
    rw [shapeO] at h no
    simp only [bind_pure] at h no
    exact clean_block H ch code _ _ _ _ no h
termination_by sizeOf otherwise
decreasing_by
  all_goals try subst shape
  all_goals try subst shapeO
  all_goals simp_wf
  all_goals omega

theorem clean_stmt (H : H0) (ch : List Int) (one : «typed».«TStmt») : StmtClean H ch one := by
  intro k s t r no h
  rw [«claims».«runStatement».eq_def] at h
  rw [«check».«statementResumes».eq_def] at no
  cases one with
  | «TLet» a b value c d =>
    simp only [bind_pure] at h no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch value _ _ _ _ no hx
    cases used_clean H part h
    exact part
  | «TReturn» line value =>
    simp only [bind_pure] at h no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := option_clean H ch value (fun v e => clean_expr H ch v) no _ _ _ _ hx
    try simp only [pure_bind] at h
    rcases part with c | c | c <;> rw [c] at h <;> simp only at h
    · cases pure_okE h; exact .inr (.inl rfl)
    · cases pure_okE h; exact .inr (.inl c)
    · cases pure_okE h; exact .inr (.inr c)
  | «TIf» line condition yes otherwise =>
    simp only [bind_pure] at h no
    obtain ⟨n1, n23⟩ := or_no no
    obtain ⟨n2, n3⟩ := or_no n23
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch condition _ _ _ _ n1 hx
    obtain ⟨x', h2, h⟩ := then_ok h
    cases used_clean H part h2
    try simp only [pure_bind] at h
    refine after_clean (k := fun run_ => liftM («claims».«pick» ch run_.«at») >>= fun p =>
        if (p == (0 : Int)) = true then
          liftM (add run_.«at» 1) >>= fun n => «claims».«runBlock» H yes ch n
        else liftM (add run_.«at» 1) >>= fun n => «claims».«runElse» H otherwise ch n) part h (fun h => ?_)
    obtain ⟨p, _, h⟩ := then_ok h
    split at h
    · obtain ⟨n, _, h⟩ := then_ok h
      exact clean_block H ch yes _ _ _ _ n2 h
    · obtain ⟨n, _, h⟩ := then_ok h
      exact clean_else H ch otherwise _ _ _ _ n3 h
  | «TExprStmt» line value =>
    simp only [bind_pure] at h no
    exact clean_expr H ch value _ _ _ _ no h
  | «TTry» line tried clauses names =>
    simp only [bind_pure] at h no
    exact clean_block H ch tried _ _ _ _ no h
termination_by sizeOf one

theorem clean_node (H : H0) (ch : List Int) (node : «typed».«TNode») :
    ∀ k s t r, quietNode node = some (.ok false) → «claims».«runNode» H node ch k s = some (.ok r, t) →
      Clean r.«end» := by
  intro k s t r no h
  rw [«claims».«runNode».eq_def] at h
  unfold quietNode at no
  rw [«check».«resumes».eq_def] at no
  have one : ∀ (x : Ex), sizeOf x < sizeOf node → «check».«resumes» x = some (.ok false) →
      ∀ k s t r, «claims».«runExpr» H x ch k s = some (.ok r, t) → Clean r.«end» :=
    fun x _ q k s t r h => clean_expr H ch x k s t r q h
  cases shape : node with
  | «TResume» argument =>
    rw [shape] at h no
    simp only [bind_pure] at no
    cases no
  | «TResumeValue» _ =>
    rw [shape] at h no
    simp only [bind_pure] at no
    cases no
  | «TIs» subject a b =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch subject _ _ _ _ no hx
    cases used_clean H part h
    exact part
  | «TDecode» subject a =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch subject _ _ _ _ no hx
    cases used_clean H part h
    exact part
  | «TEncode» subject a =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch subject _ _ _ _ no hx
    cases used_clean H part h
    exact part
  | «TBuiltin» a args b =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    exact list_clean H args ch (fun x hx => clean_expr H ch x) (anyResumes_all _ no) _ _ _ _ h
  | «TDirect» a b args c d =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    exact list_clean H args ch (fun x hx => clean_expr H ch x) (anyResumes_all _ no) _ _ _ _ h
  | «TClosureCall» function args a b =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨n1, n2⟩ := or_no no
    refine list_clean H ([function] ++ args) ch (fun x hx => clean_expr H ch x) (fun x hx => ?_) _ _ _ _ h
    rcases List.mem_cons.mp (by simpa using hx : x ∈ function :: args) with e | e
    · subst e; exact n1
    · exact anyResumes_all _ n2 x e
  | «TPerform» a b c args d =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    exact list_clean H args ch (fun x hx => clean_expr H ch x) (anyResumes_all _ no) _ _ _ _ h
  | «TField» record a =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch record _ _ _ _ no hx
    cases used_clean H part h
    exact part
  | «TIndex» items index =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨n1, n2⟩ := or_no no
    refine list_clean H ([items] ++ [index]) ch (fun x hx => clean_expr H ch x) (fun x hx => ?_) _ _ _ _ h
    rcases (by simpa using hx : x = items ∨ x = index) with e | e
    · subst e; exact n1
    · subst e; exact n2
  | «TRecordValue» spread values a =>
    rw [shape] at h no
    simp only [bind_pure, fieldExpr_is, map_is, map_lift, liftM_pure, pure_bind] at h no
    obtain ⟨n1, n2⟩ := or_no no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := option_clean H ch spread (fun v e => clean_expr H ch v) n1 _ _ _ _ hx
    obtain ⟨y, hy, h⟩ := then_ok h
    cases used_clean H part hy
    try simp only [pure_bind] at h
    refine after_clean (k := fun run_ => «claims».«runAll» H (values.map fieldValue) 0 ch run_.«at») part h (fun h => ?_)
    exact list_clean H _ ch (fun x hx => clean_expr H ch x) (valuesResume_all _ n2) _ _ _ _ h
  | «TListValue» items =>
    rw [shape] at h no
    simp only [bind_pure, itemExpr_is, map_is, map_lift, liftM_pure, pure_bind] at h no
    exact list_clean H _ ch (fun x hx => clean_expr H ch x) (itemsResume_all _ no) _ _ _ _ h
  | «TMatch» subject arms =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨n1, n2⟩ := or_no no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch subject _ _ _ _ n1 hx
    obtain ⟨y, hy, h⟩ := then_ok h
    cases used_clean H part hy
    try simp only [pure_bind] at h
    refine after_clean (k := fun run_ => «claims».«runArm» H arms ch run_.«at») part h (fun h => ?_)
    exact arm_run H ch arms Clean clean_stopped
      (fun arm m k s t r h => clean_body H ch (armBody arm) k s t r (armsResume_all _ n2 arm m) h) _ _ _ _ h
  | «TBinary» operator left right a =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨n1, n2⟩ := or_no no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch left _ _ _ _ n1 hx
    obtain ⟨y, hy, h⟩ := then_ok h
    cases used_clean H part hy
    try simp only [pure_bind] at h
    rcases part with c | c | c <;> rw [c] at h <;> simp only at h
    · have go : (liftM (add x.«at» 1) >>= fun n => «claims».«runExpr» H right ch n >>= fun y =>
          liftM («claims».«used» y) : E S Er Run) u = some (.ok r, u) → Clean r.«end» := by
        intro h
        obtain ⟨n, _, h⟩ := then_ok h
        obtain ⟨y', hy', h⟩ := then_ok h
        have part := clean_expr H ch right _ _ _ _ n2 hy'
        cases used_clean H part h
        exact part
      have skip : (liftM (add x.«at» 1) >>= fun n => pure { «at» := n, «end» := .«Goes» false } : E S Er Run) u
          = some (.ok r, u) → Clean r.«end» := by
        intro h
        obtain ⟨n, _, h⟩ := then_ok h
        cases pure_okE h
        exact clean_goes
      repeat' split at h
      all_goals first
        | exact go h
        | exact skip h
        | (obtain ⟨p, _, h⟩ := then_ok h
           split at h
           · exact skip h
           · exact go h)
        | contradiction
    · cases pure_okE h; exact .inr (.inl c)
    · cases pure_okE h; exact .inr (.inr c)
  | «TNot» operand =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch operand _ _ _ _ no hx
    cases used_clean H part h
    exact part
  | «TChoose» condition yes no' =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨n1, n23⟩ := or_no no
    obtain ⟨n2, n3⟩ := or_no n23
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch condition _ _ _ _ n1 hx
    obtain ⟨y, hy, h⟩ := then_ok h
    cases used_clean H part hy
    try simp only [pure_bind] at h
    refine after_clean (k := fun run_ => liftM («claims».«pick» ch run_.«at») >>= fun p =>
        if (p == (0 : Int)) = true then
          liftM (add run_.«at» 1) >>= fun n => «claims».«runExpr» H yes ch n
        else liftM (add run_.«at» 1) >>= fun n => «claims».«runExpr» H no' ch n) part h (fun h => ?_)
    obtain ⟨p, _, h⟩ := then_ok h
    split at h
    · obtain ⟨n, _, h⟩ := then_ok h
      exact clean_expr H ch yes _ _ _ _ n2 h
    · obtain ⟨n, _, h⟩ := then_ok h
      exact clean_expr H ch no' _ _ _ _ n3 h
  | «TNegate» operand =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch operand _ _ _ _ no hx
    cases used_clean H part h
    exact part
  | «TLiteral» operand =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := clean_expr H ch operand _ _ _ _ no hx
    cases used_clean H part h
    exact part
  | «TConstruct» a args =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    exact list_clean H args ch (fun x hx => clean_expr H ch x) (anyResumes_all _ no) _ _ _ _ h
  | «TLetIn» bindings result =>
    rw [shape] at h no
    simp only [bind_pure, fieldExpr_is, map_is, map_lift, liftM_pure, pure_bind] at h no
    obtain ⟨n1, n2⟩ := or_no no
    obtain ⟨x, hx, h⟩ := then_ok h
    have part := list_clean H _ ch (fun x hx => clean_expr H ch x) (valuesResume_all _ n1) _ _ _ _ hx
    try simp only [pure_bind] at h
    refine after_clean (k := fun run_ => «claims».«runExpr» H result ch run_.«at») part h (fun h => ?_)
    exact clean_expr H ch result _ _ _ _ n2 h
  | «TLambda» a body b =>
    rw [shape] at h no
    simp only [bind_pure] at h no
    obtain ⟨x, hx, h⟩ := then_ok h
    rw [no] at hx
    have is := lifted_ok hx
    cases is
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases pure_okE h
    exact clean_goes
  | _ =>
    rw [shape] at h no
    try simp only [bind_pure] at h
    cases pure_okE h; exact clean_goes
termination_by sizeOf node
decreasing_by
  all_goals try subst shape
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hx; omega)
    | (have := fields_smaller _ x hx; omega)
    | (have := items_smaller _ x hx; omega)
    | (have := arm_smaller arm; have := List.sizeOf_lt_of_mem m; omega)
    | (simp at hx; rcases hx with e | e <;> first | (subst e; omega) | (have := List.sizeOf_lt_of_mem e; omega))
    | (have := congrArg sizeOf e; simp at this; omega)

end

/-! ## What the check accepts -/

set_option maxHeartbeats 1000000

theorem fine_left (flag b : Bool) : Fine flag (.«Left» b) := ⟨(fun x => by cases x), (fun _ x => by cases x)⟩
theorem fine_goes_true : Fine true (.«Goes» true) := ⟨(fun x => by cases x), (fun x => by cases x)⟩

/-- What `runExpr` does with a run of a node leaves a fine one fine. -/
theorem after_fine_expr (H : H0) {flag : Bool} {kind : «shapes».«Type»} {one r : Run} {s t : S}
    (c : Fine flag one.«end»)
    (h : (match one.«end» with
        | .«Goes» _ => (do
            let never ← «types».«isNever» H kind
            if never = true then pure { «at» := one.«at», «end» := .«Stopped» } else pure one : E S Er Run)
        | .«Left» _ => pure one
        | .«Stopped» => pure one
        | .«Wrong» => pure one) s = some (.ok r, t)) : Fine flag r.«end» := by
  cases e : one.«end» with
  | «Goes» b =>
    rw [e] at h; simp only at h
    obtain ⟨never, _, h⟩ := then_ok h
    split at h
    · cases pure_okE h; exact fine_stopped _
    · cases pure_okE h; exact c
  | «Left» b => rw [e] at h; simp only at h; cases pure_okE h; exact c
  | «Stopped» => rw [e] at h; simp only at h; cases pure_okE h; exact c
  | «Wrong» => exact absurd e c.1

theorem unresumed (H : H0) (ch : List Int) (x : Ex) (no : «check».«resumes» x = some (.ok false))
    (flag : Bool) (k : Int) (s t : S) (r : Run) (h : «claims».«runExpr» H x ch k s = some (.ok r, t)) :
    Fine flag r.«end» :=
  fine_clean (clean_expr H ch x k s t r no h)

theorem argument_quiet {σ ε : Type} (hA : «world».«Abort».Ops σ ε) (c : _) (argument : Option Ex) (w w' : σ)
    (ok : «check».«checkArgument» hA c argument w = some (.ok (), w')) :
    «check».«optionResumes» argument = some (.ok false) := by
  rw [«check».«checkArgument».eq_def] at ok
  rw [«check».«optionResumes».eq_def]
  cases argument with
  | none => rfl
  | some v =>
    simp only [bind_pure] at ok ⊢
    obtain ⟨b, _, hb, ok⟩ := then_any ok
    have no := lifted_ok hb
    cases b
    · exact no
    · simp only [↓reduceIte] at ok
      obtain ⟨_, _, _, ok⟩ := then_any ok
      obtain ⟨_, _, _, ok⟩ := then_any ok
      obtain ⟨_, _, ok, _⟩ := then_any ok
      exact (stops ok).elim

theorem tail_arms {σ ε : Type} (hT : «types».«Types».Ops σ ε) (hA : «world».«Abort».Ops σ ε) (c : _) (line : Int)
    (arms : List «typed».«TArm») : ∀ (w w' : σ), «check».«tailArms» hT hA c line arms w = some (.ok (), w') →
    ∀ arm ∈ arms, ∃ a a', «check».«tailArm» hT hA c line (armBody arm) a = some (.ok (), a') := by
  induction arms with
  | nil => intro _ _ _ arm m; cases m
  | cons f rest ih =>
    intro w w' ok arm m
    obtain ⟨l, p, body⟩ := f
    rw [«check».«tailArms».eq_def] at ok
    simp only [bind_pure] at ok
    obtain ⟨_, _, one, ok⟩ := then_any ok
    obtain ⟨_, _, more, _⟩ := then_any ok
    cases m with
    | head => exact ⟨_, _, one⟩
    | tail _ m => exact ih _ _ more arm m

/-- Each statement is fine to have after it what follows it, so the list is fine. -/
theorem fine_statements {σ ε : Type} (hT : «types».«Types».Ops σ ε) (hA : «world».«Abort».Ops σ ε) (c : _) (line : Int)
    (statements : List «typed».«TStmt») (flag : Bool) (H : H0) (ch : List Int)
    (each : ∀ one ∈ statements, ∀ (at' : Int) (w w' : σ), Trellis.index statements at' = some (.ok one) →
      «check».«tailStatement» hT hA c line statements at' flag w = some (.ok (), w') →
      ∀ k s t r, «claims».«runStatement» H one ch k s = some (.ok r, t) →
        Fine (flag && (at'.toNat + 1 == statements.length)) r.«end») :
    ∀ (n : Nat) (start : Int) (w w' : σ), statements.length - start.toNat = n → 0 ≤ start →
      «check».«tailStatements» hT hA c line statements start flag w = some (.ok (), w') →
      ∀ k s t r, «claims».«runStatements» H statements start ch k s = some (.ok r, t) → Fine flag r.«end» := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro start w w' hn nonneg ok k s t r h
    rw [«claims».«runStatements».eq_def] at h
    rw [«check».«tailStatements».eq_def] at ok
    simp only [show ¬start < 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
    by_cases past : start ≥ Trellis.length statements
    · simp only [past, decide_true, ↓reduceIte] at h
      cases pure_okE h
      exact fine_clean clean_goes
    · simp only [past, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
      have before : start < Trellis.length statements := by omega
      simp only [before, decide_true, ↓reduceIte, bind_pure] at ok
      obtain ⟨_, _, oneOk, ok⟩ := then_any ok
      obtain ⟨d, _, hd, ok⟩ := then_any ok
      obtain ⟨_, _, restOk, _⟩ := then_any ok
      obtain ⟨x, hx, h⟩ := then_ok h
      have at' := lifted_ok hx
      obtain ⟨_, _, lt⟩ := index_drop at'
      have mem := index_mem at'
      obtain ⟨one, h1, h⟩ := then_ok h
      have first := each x mem start _ _ at' oneOk _ _ _ _ h1
      obtain ⟨after, hafter, h⟩ := then_ok h
      have afterIs := add_ok (lifted_ok hafter)
      have size : Trellis.length statements = (statements.length : Int) := rfl
      split at h
      · rename_i last
        cases pure_okE h
        have : (start.toNat + 1 == statements.length) = true := by
          simp only [decide_eq_true_eq] at last
          simp; omega
        rw [this, Bool.and_true] at first
        exact first
      · rename_i more
        simp only [decide_eq_true_eq] at more
        have : (start.toNat + 1 == statements.length) = false := by
          simp; omega
        rw [this, Bool.and_false] at first
        try simp only [pure_bind] at h
        obtain ⟨one', h2, h⟩ := then_ok h
        cases used_ok first h2
        cases e : one.«end» with
        | «Goes» b =>
          rw [e] at h; simp only at h
          obtain ⟨next, hnext, h⟩ := then_ok h
          have nextIs := add_ok (lifted_ok hnext)
          have : d = next := by
            have a := lifted_ok hd
            rw [lifted_ok hnext] at a; cases a; rfl
          subst this
          exact ih (statements.length - d.toNat) (by omega) d _ _ rfl (by omega) restOk _ _ _ r h
        | «Left» b => rw [e] at h; simp only at h; cases pure_okE h; rw [e]; exact fine_left _ _
        | «Stopped» => rw [e] at h; simp only at h; cases pure_okE h; rw [e]; exact fine_stopped _
        | «Wrong» => exact absurd e first.1

theorem statement_arms {σ ε : Type} (hT : «types».«Types».Ops σ ε) (hA : «world».«Abort».Ops σ ε) (c : _) (line : Int)
    (statements : List «typed».«TStmt») (at' : Int) (flag : Bool)
    (arms : List «typed».«TArm») : ∀ (w w' : σ),
    «check».«statementArms» hT hA c line statements at' arms flag w = some (.ok (), w') →
    ∀ arm ∈ arms, ∃ a a', «check».«statementArm» hT hA c line statements at' (armBody arm) flag a = some (.ok (), a') := by
  induction arms with
  | nil => intro _ _ _ arm m; cases m
  | cons f rest ih =>
    intro w w' ok arm m
    obtain ⟨l, p, body⟩ := f
    rw [«check».«statementArms».eq_def] at ok
    simp only [bind_pure] at ok
    obtain ⟨_, _, one, ok⟩ := then_any ok
    obtain ⟨_, _, more, _⟩ := then_any ok
    cases m with
    | head => exact ⟨_, _, one⟩
    | tail _ m => exact ih _ _ more arm m

mutual

theorem fine_expr {σ ε : Type} (hT : «types».«Types».Ops σ ε) (hA : «world».«Abort».Ops σ ε) (c : _) (line : Int)
    (x : Ex) (w w' : σ) (ok : «check».«tailExpr» hT hA c line x w = some (.ok (), w'))
    (H : H0) (ch : List Int) (k : Int) (s t : S) (r : Run)
    (h : «claims».«runExpr» H x ch k s = some (.ok r, t)) : Fine true r.«end» := by
  rw [«check».«tailExpr».eq_def] at ok
  cases shape : x with
  | «TExpr» at' kind coercion node =>
    rw [shape] at ok h
    simp only [bind_pure] at ok
    cases shapeN : node with
    | «TResume» argument =>
      rw [shapeN] at ok h
      simp only [bind_pure] at ok
      obtain ⟨_, _, ok, _⟩ := then_any ok
      have no := argument_quiet hA c argument _ _ ok
      rw [«claims».«runExpr».eq_def] at h
      simp only [bind_pure] at h
      obtain ⟨one, h1, h⟩ := then_ok h
      try simp only [pure_bind] at h
      refine after_fine_expr H ?_ h
      rw [«claims».«runNode».eq_def] at h1
      simp only [bind_pure] at h1
      obtain ⟨y, hy, h1⟩ := then_ok h1
      have part := option_clean H ch argument (fun v e => clean_expr H ch v) no _ _ _ _ hy
      obtain ⟨y', hy', h1⟩ := then_ok h1
      cases used_clean H part hy'
      try simp only [pure_bind] at h1
      rcases part with p | p | p <;> rw [p] at h1 <;> simp only at h1
      · cases pure_okE h1; exact fine_goes_true
      · cases pure_okE h1; exact fine_clean (.inr (.inl p))
      · cases pure_okE h1; exact fine_clean (.inr (.inr p))
    | «TMatch» subject arms =>
      rw [shapeN] at ok h
      simp only [bind_pure] at ok
      obtain ⟨b, _, hb, ok⟩ := then_any ok
      have no := lifted_ok hb
      cases b
      case true =>
        simp only [↓reduceIte] at ok
        obtain ⟨_, _, _, ok⟩ := then_any ok
        obtain ⟨_, _, ok, _⟩ := then_any ok
        exact (stops ok).elim
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨_, _, ok, _⟩ := then_any ok
      have each := tail_arms hT hA c line arms _ _ ok
      rw [«claims».«runExpr».eq_def] at h
      simp only [bind_pure] at h
      obtain ⟨one, h1, h⟩ := then_ok h
      try simp only [pure_bind] at h
      refine after_fine_expr H ?_ h
      rw [«claims».«runNode».eq_def] at h1
      simp only [bind_pure] at h1
      obtain ⟨y, hy, h1⟩ := then_ok h1
      have part := clean_expr H ch subject _ _ _ _ no hy
      obtain ⟨y', hy', h1⟩ := then_ok h1
      cases used_clean H part hy'
      try simp only [pure_bind] at h1
      rcases part with p | p | p <;> rw [p] at h1 <;> simp only at h1
      · exact arm_run H ch arms (Fine true) (fine_stopped _)
          (fun arm m k s t r h => by
            obtain ⟨a, a', ok⟩ := each arm m
            exact fine_tailArm hT hA c line (armBody arm) a a' ok H ch k s t r h) _ _ _ _ h1
      · cases pure_okE h1; exact fine_clean (.inr (.inl p))
      · cases pure_okE h1; exact fine_clean (.inr (.inr p))
    | «TChoose» condition yes no' =>
      rw [shapeN] at ok h
      simp only [bind_pure] at ok
      obtain ⟨b, _, hb, ok⟩ := then_any ok
      have no := lifted_ok hb
      cases b
      case true =>
        simp only [↓reduceIte] at ok
        obtain ⟨_, _, _, ok⟩ := then_any ok
        obtain ⟨_, _, ok, _⟩ := then_any ok
        exact (stops ok).elim
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨_, _, okYes, ok⟩ := then_any ok
      obtain ⟨_, _, okNo, _⟩ := then_any ok
      rw [«claims».«runExpr».eq_def] at h
      simp only [bind_pure] at h
      obtain ⟨one, h1, h⟩ := then_ok h
      try simp only [pure_bind] at h
      refine after_fine_expr H ?_ h
      rw [«claims».«runNode».eq_def] at h1
      simp only [bind_pure] at h1
      obtain ⟨y, hy, h1⟩ := then_ok h1
      have part := clean_expr H ch condition _ _ _ _ no hy
      obtain ⟨y', hy', h1⟩ := then_ok h1
      cases used_clean H part hy'
      try simp only [pure_bind] at h1
      rcases part with p | p | p <;> rw [p] at h1 <;> simp only at h1
      · obtain ⟨n, _, h1⟩ := then_ok h1
        split at h1
        · obtain ⟨m, _, h1⟩ := then_ok h1
          exact fine_expr hT hA c line yes _ _ okYes H ch _ _ _ _ h1
        · obtain ⟨m, _, h1⟩ := then_ok h1
          exact fine_expr hT hA c line no' _ _ okNo H ch _ _ _ _ h1
      · cases pure_okE h1; exact fine_clean (.inr (.inl p))
      · cases pure_okE h1; exact fine_clean (.inr (.inr p))
    | _ =>
      rw [shapeN] at ok h
      try simp only [bind_pure] at ok
      obtain ⟨b, _, hb, ok⟩ := then_any ok
      have hb := lifted_ok hb
      cases b
      · exact unresumed H ch _ hb true k s t r h
      · simp only [↓reduceIte] at ok
        obtain ⟨_, _, _, ok⟩ := then_any ok
        obtain ⟨_, _, ok, _⟩ := then_any ok
        exact (stops ok).elim
termination_by sizeOf x
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals try have := arm_smaller arm
  all_goals try have := List.sizeOf_lt_of_mem m
  all_goals omega


theorem fine_tailArm {σ ε : Type} (hT : «types».«Types».Ops σ ε) (hA : «world».«Abort».Ops σ ε) (c : _) (line : Int)
    (body : «typed».«TBody») (w w' : σ) (ok : «check».«tailArm» hT hA c line body w = some (.ok (), w'))
    (H : H0) (ch : List Int) (k : Int) (s t : S) (r : Run)
    (h : «claims».«runBody» H body ch k s = some (.ok r, t)) : Fine true r.«end» := by
  rw [«check».«tailArm».eq_def] at ok
  rw [«claims».«runBody».eq_def] at h
  cases shapeB : body with
  | «TBlockBody» code =>
    rw [shapeB] at ok h
    simp only [bind_pure] at ok h
    obtain ⟨_, _, ok, _⟩ := then_any ok
    exact fine_true (fine_block hT hA c line code false _ _ ok H ch k s t r h)
  | «TExprBody» e =>
    rw [shapeB] at ok h
    simp only [bind_pure] at ok h
    obtain ⟨_, _, ok, _⟩ := then_any ok
    exact fine_expr hT hA c line e _ _ ok H ch k s t r h
termination_by sizeOf body
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals try have := arm_smaller arm
  all_goals try have := List.sizeOf_lt_of_mem m
  all_goals omega

theorem fine_block {σ ε : Type} (hT : «types».«Types».Ops σ ε) (hA : «world».«Abort».Ops σ ε) (c : _) (line : Int)
    (code : «typed».«TBlock») (flag : Bool) (w w' : σ)
    (ok : «check».«tailBlock» hT hA c line code flag w = some (.ok (), w'))
    (H : H0) (ch : List Int) (k : Int) (s t : S) (r : Run)
    (h : «claims».«runBlock» H code ch k s = some (.ok r, t)) : Fine flag r.«end» := by
  rw [«check».«tailBlock».eq_def] at ok
  rw [«claims».«runBlock».eq_def] at h
  cases shapeC : code with
  | «TBlock» l statements returns =>
    rw [shapeC] at ok h
    simp only [bind_pure] at ok h
    obtain ⟨_, _, ok, _⟩ := then_any ok
    refine fine_statements hT hA c line statements flag H ch ?_ _ 0 _ _ rfl (by omega) ok k s t r h
    intro one m at' a a' here oneOk k s t r h
    exact fine_stmt hT hA c line statements one at' flag a a' here oneOk H ch k s t r h
termination_by sizeOf code
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals try have := arm_smaller arm
  all_goals try have := List.sizeOf_lt_of_mem m
  all_goals omega

theorem fine_stmt {σ ε : Type} (hT : «types».«Types».Ops σ ε) (hA : «world».«Abort».Ops σ ε) (c : _) (line : Int)
    (statements : List «typed».«TStmt») (one : «typed».«TStmt») (at' : Int) (flag : Bool) (w w' : σ)
    (here : Trellis.index statements at' = some (.ok one))
    (ok : «check».«tailStatement» hT hA c line statements at' flag w = some (.ok (), w'))
    (H : H0) (ch : List Int) (k : Int) (s t : S) (r : Run)
    (h : «claims».«runStatement» H one ch k s = some (.ok r, t)) :
    Fine (flag && (at'.toNat + 1 == statements.length)) r.«end» := by
  obtain ⟨_, nonneg, lt⟩ := index_drop here
  rw [«check».«tailStatement».eq_def] at ok
  simp only [bind_pure] at ok
  obtain ⟨last, _, hlast, ok⟩ := then_any ok
  have lastIs : last = (statements.length : Int) - 1 := by
    have x := lifted_ok hlast
    unfold Trellis.sub at x
    have := ((checked_eq_ok _ _).mp x).2
    rw [← this]; rfl
  obtain ⟨il, _, hil, ok⟩ := then_any ok
  cases pure_okE hil
  obtain ⟨x, _, hx, ok⟩ := then_any ok
  have xIs : x = one := by
    have y := lifted_ok hx
    rw [here] at y; cases y; rfl
  subst xIs
  have flags : (if flag = true then (pure (at' == last) : E σ ε Bool) else pure false)
      = pure (flag && (at'.toNat + 1 == statements.length)) := by
    cases flag
    · rfl
    · have : (at' == last) = (at'.toNat + 1 == statements.length) := by
        rw [Bool.eq_iff_iff]; simp; omega
      simp [this]
  have isLastIs : (at' == last) = (at'.toNat + 1 == statements.length) := by
    rw [Bool.eq_iff_iff]; simp; omega
  try simp only [pure_bind] at ok
  have resumeless : ∀ (w w' : σ), «check».«noResume» hA c statements at' w = some (.ok (), w') →
      Fine (flag && (at'.toNat + 1 == statements.length)) r.«end» := by
    intro a a' no
    rw [«check».«noResume».eq_def] at no
    simp only [bind_pure] at no
    obtain ⟨y, _, hy, no⟩ := then_any no
    have y' := lifted_ok hy
    rw [here] at y'; cases y'
    obtain ⟨b, _, hb, no⟩ := then_any no
    have quiet := lifted_ok hb
    cases b
    · exact fine_clean (clean_stmt H ch x k s t r quiet h)
    · simp only [↓reduceIte] at no
      obtain ⟨_, _, _, no⟩ := then_any no
      obtain ⟨_, _, _, no⟩ := then_any no
      obtain ⟨_, _, no, _⟩ := then_any no
      exact (stops no).elim
  cases shape : x with
  | «TReturn» l value =>
    rw [shape] at ok h
    rw [«claims».«runStatement».eq_def] at h
    simp only [bind_pure, pure_bind] at ok h
    cases value with
    | none =>
      try simp only at ok
      obtain ⟨_, _, _, ok⟩ := then_any ok
      obtain ⟨_, _, ok, _⟩ := then_any ok
      exact (stops ok).elim
    | some written =>
      try simp only at ok
      obtain ⟨_, _, ok, _⟩ := then_any ok
      obtain ⟨y, hy, h⟩ := then_ok h
      rw [«claims».«runOption».eq_def] at hy
      simp only [bind_pure] at hy
      have part := fine_expr hT hA c line written _ _ ok H ch _ _ _ _ hy
      try simp only [pure_bind] at h
      cases e : y.«end» with
      | «Goes» b => rw [e] at h; simp only at h; cases pure_okE h; exact fine_left _ _
      | «Left» b => rw [e] at h; simp only at h; cases pure_okE h; rw [e]; exact fine_left _ _
      | «Stopped» => rw [e] at h; simp only at h; cases pure_okE h; rw [e]; exact fine_stopped _
      | «Wrong» => exact absurd e part.1
  | «TIf» l condition yes otherwise =>
    rw [shape] at ok h
    try simp only [pure_bind] at ok
    have passed : ∃ a a', «check».«tailConditional» hT hA c line (.«TIf» l condition yes otherwise)
        (flag && (at'.toNat + 1 == statements.length)) a = some (.ok (), a') := by
      cases flag
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.false_and] at ok ⊢
        obtain ⟨_, _, ok, _⟩ := then_any ok
        exact ⟨_, _, ok⟩
      · simp only [↓reduceIte, pure_bind, Bool.true_and, isLastIs] at ok ⊢
        obtain ⟨_, _, ok, _⟩ := then_any ok
        exact ⟨_, _, ok⟩
    obtain ⟨a, a', ok⟩ := passed
    exact fine_if hT hA c line l condition yes otherwise _ _ _ ok H ch k s t r h
  | «TExprStmt» l value =>
    rw [shape] at ok h
    try simp only [pure_bind] at ok
    have passed : ∃ a a', «check».«tailValue» hT hA c line statements at' value
        (flag && (at'.toNat + 1 == statements.length)) a = some (.ok (), a') := by
      cases flag
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.false_and] at ok ⊢
        obtain ⟨_, _, ok, _⟩ := then_any ok
        exact ⟨_, _, ok⟩
      · simp only [↓reduceIte, pure_bind, Bool.true_and, isLastIs] at ok ⊢
        obtain ⟨_, _, ok, _⟩ := then_any ok
        exact ⟨_, _, ok⟩
    obtain ⟨_, _, ok⟩ := passed
    rw [«claims».«runStatement».eq_def] at h
    simp only [bind_pure] at h
    rw [«check».«tailValue».eq_def] at ok
    cases shapeV : value with
    | «TExpr» a kind coercion node =>
      rw [shapeV] at ok h
      simp only [bind_pure] at ok
      cases shapeN : node with
      | «TMatch» subject arms =>
        rw [shapeN] at ok h
        simp only [bind_pure] at ok
        obtain ⟨b, _, hb, ok⟩ := then_any ok
        have no := lifted_ok hb
        cases b
        case true =>
          simp only [↓reduceIte] at ok
          obtain ⟨_, _, _, ok⟩ := then_any ok
          obtain ⟨_, _, _, ok⟩ := then_any ok
          obtain ⟨_, _, ok, _⟩ := then_any ok
          exact (stops ok).elim
        simp only [Bool.false_eq_true, ↓reduceIte] at ok
        obtain ⟨_, _, ok, _⟩ := then_any ok
        have each := statement_arms hT hA c line statements at' _ arms _ _ ok
        rw [«claims».«runExpr».eq_def] at h
        simp only [bind_pure] at h
        obtain ⟨one, h1, h⟩ := then_ok h
        try simp only [pure_bind] at h
        refine after_fine_expr H ?_ h
        rw [«claims».«runNode».eq_def] at h1
        simp only [bind_pure] at h1
        obtain ⟨y, hy, h1⟩ := then_ok h1
        have part := clean_expr H ch subject _ _ _ _ no hy
        obtain ⟨y', hy', h1⟩ := then_ok h1
        cases used_clean H part hy'
        try simp only [pure_bind] at h1
        rcases part with p | p | p <;> rw [p] at h1 <;> simp only at h1
        · exact arm_run H ch arms (Fine _) (fine_stopped _)
            (fun arm m k s t r h => by
              obtain ⟨a, a', ok⟩ := each arm m
              exact fine_statementArm hT hA c line statements at' (armBody arm) _ a a' ok H ch k s t r h) _ _ _ _ h1
        · cases pure_okE h1; exact fine_clean (.inr (.inl p))
        · cases pure_okE h1; exact fine_clean (.inr (.inr p))
      | _ =>
        rw [shapeN] at ok
        rw [shapeN] at h
        try simp only [bind_pure] at ok
        obtain ⟨_, _, ok, _⟩ := then_any ok
        rw [«check».«plainStatement».eq_def] at ok
        simp only [bind_pure] at ok
        cases g : (flag && (at'.toNat + 1 == statements.length))
        · rw [g] at ok resumeless
          simp only [Bool.false_eq_true, ↓reduceIte] at ok
          obtain ⟨_, _, ok, _⟩ := then_any ok
          exact resumeless _ _ ok
        · rw [g] at ok
          simp only [↓reduceIte] at ok
          obtain ⟨_, _, ok, _⟩ := then_any ok
          exact fine_expr hT hA c line _ _ _ ok H ch k s t r h
  | «TLet» a b d e f =>
    rw [shape] at ok
    try simp only [pure_bind] at ok
    obtain ⟨_, _, ok, _⟩ := then_any ok
    exact resumeless _ _ ok
  | «TTry» a b d e =>
    rw [shape] at ok
    try simp only [pure_bind] at ok
    obtain ⟨_, _, ok, _⟩ := then_any ok
    exact resumeless _ _ ok
termination_by sizeOf one
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals try have := arm_smaller arm
  all_goals try have := List.sizeOf_lt_of_mem m
  all_goals omega

theorem fine_if {σ ε : Type} (hT : «types».«Types».Ops σ ε) (hA : «world».«Abort».Ops σ ε) (c : _) (line : Int)
    (l : Int) (condition : Ex) (yes : «typed».«TBlock») (otherwise : «typed».«TElse») (flag : Bool) (w w' : σ)
    (ok : «check».«tailConditional» hT hA c line (.«TIf» l condition yes otherwise) flag w = some (.ok (), w'))
    (H : H0) (ch : List Int) (k : Int) (s t : S) (r : Run)
    (h : «claims».«runStatement» H (.«TIf» l condition yes otherwise) ch k s = some (.ok r, t)) :
    Fine flag r.«end» := by
  rw [«check».«tailConditional».eq_def] at ok
  rw [«claims».«runStatement».eq_def] at h
  simp only [bind_pure] at ok h
  obtain ⟨b, _, hb, ok⟩ := then_any ok
  have no := lifted_ok hb
  cases b
  case true =>
    simp only [↓reduceIte] at ok
    obtain ⟨_, _, _, ok⟩ := then_any ok
    obtain ⟨_, _, ok, _⟩ := then_any ok
    exact (stops ok).elim
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨_, _, okYes, ok⟩ := then_any ok
  obtain ⟨x, hx, h⟩ := then_ok h
  have part := clean_expr H ch condition _ _ _ _ no hx
  obtain ⟨x', h2, h⟩ := then_ok h
  cases used_clean H part h2
  try simp only [pure_bind] at h
  rcases part with p | p | p <;> rw [p] at h <;> simp only at h
  · obtain ⟨n, _, h⟩ := then_ok h
    split at h
    · obtain ⟨m, _, h⟩ := then_ok h
      exact fine_block hT hA c line yes flag _ _ okYes H ch _ _ _ _ h
    · obtain ⟨m, _, h⟩ := then_ok h
      rw [«claims».«runElse».eq_def] at h
      cases shapeO : otherwise with
      | «TNoElse» =>
        rw [shapeO] at ok h
        simp only [bind_pure] at ok h
        cases pure_okE h
        cases flag
        · exact fine_clean clean_goes
        · simp only [↓reduceIte] at ok
          obtain ⟨_, _, _, ok⟩ := then_any ok
          obtain ⟨_, _, ok, _⟩ := then_any ok
          exact (stops ok).elim
      | «TElseIf» nested =>
        rw [shapeO] at ok h
        simp only [bind_pure] at ok h
        obtain ⟨_, _, ok, _⟩ := then_any ok
        cases shapeI : nested with
        | «TIf» a b d e =>
          rw [shapeI] at ok h
          simp only [bind_pure] at h
          exact fine_if hT hA c line a b d e flag _ _ ok H ch _ _ _ _ h
        | _ =>
          rw [shapeI] at h
          try simp only [bind_pure] at h
          cases pure_okE h; exact fine_stopped _
      | «TElseBlock» code =>
        rw [shapeO] at ok h
        simp only [bind_pure] at ok h
        obtain ⟨_, _, ok, _⟩ := then_any ok
        exact fine_block hT hA c line code flag _ _ ok H ch _ _ _ _ h
  · cases pure_okE h; exact fine_clean (.inr (.inl p))
  · cases pure_okE h; exact fine_clean (.inr (.inr p))
termination_by sizeOf yes + sizeOf otherwise
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals try have := arm_smaller arm
  all_goals try have := List.sizeOf_lt_of_mem m
  all_goals first | omega | (cases otherwise <;> simp <;> omega)

theorem fine_statementArm {σ ε : Type} (hT : «types».«Types».Ops σ ε) (hA : «world».«Abort».Ops σ ε) (c : _) (line : Int)
    (statements : List «typed».«TStmt») (at' : Int) (body : «typed».«TBody») (flag : Bool) (w w' : σ)
    (ok : «check».«statementArm» hT hA c line statements at' body flag w = some (.ok (), w'))
    (H : H0) (ch : List Int) (k : Int) (s t : S) (r : Run)
    (h : «claims».«runBody» H body ch k s = some (.ok r, t)) : Fine flag r.«end» := by
  rw [«check».«statementArm».eq_def] at ok
  rw [«claims».«runBody».eq_def] at h
  cases shapeB : body with
  | «TBlockBody» code =>
    rw [shapeB] at ok h
    simp only [bind_pure] at ok h
    obtain ⟨_, _, ok, _⟩ := then_any ok
    exact fine_block hT hA c line code flag _ _ ok H ch k s t r h
  | «TExprBody» e =>
    rw [shapeB] at ok h
    simp only [bind_pure] at ok h
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨b, _, hb, ok⟩ := then_any ok
      have no := lifted_ok hb
      cases b
      · exact unresumed H ch e no false k s t r h
      · simp only [↓reduceIte] at ok
        obtain ⟨_, _, _, ok⟩ := then_any ok
        obtain ⟨_, _, _, ok⟩ := then_any ok
        obtain ⟨_, _, ok, _⟩ := then_any ok
        exact (stops ok).elim
    · simp only [↓reduceIte] at ok
      obtain ⟨_, _, ok, _⟩ := then_any ok
      exact fine_expr hT hA c line e _ _ ok H ch k s t r h
termination_by sizeOf body
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals try have := arm_smaller arm
  all_goals try have := List.sizeOf_lt_of_mem m
  all_goals omega

end

/-- A `try` whose clause gives false, and that gives true, ran its block to the end. -/
theorem handled_true {σ ε L A : Type} (init : L) (body : E (σ × L) (ε ⊕ A) Bool) (final : A → E (σ × L) ε Bool)
    (s t : σ) (never : ∀ a x y, final a x ≠ some (.ok true, y))
    (h : handling init body final s = some (.ok true, t)) : ∃ w, body (s, init) = some (.ok true, w) := by
  rw [handling_run] at h
  cases e : body (s, init) with
  | none => rw [e] at h; cases h
  | some q =>
    obtain ⟨r, w⟩ := q
    rw [e] at h
    cases r with
    | ok a => cases h; exact ⟨w, rfl⟩
    | error why =>
      cases why with
      | stop why => cases h
      | raised what =>
        cases what with
        | inl x => cases h
        | inr x =>
          simp only [Option.bind_some] at h
          cases f : final x w with
          | none => rw [f] at h; cases h
          | some q =>
            obtain ⟨r, y⟩ := q
            rw [f] at h
            cases h
            exact absurd f (never _ _ _)

theorem Proof.«claims».«directClausesEndByResuming».holds : Claim.«claims».«directClausesEndByResuming».holds := by
  intro context line body choices _ h
  unfold «claims».«directClausesEndByResuming» at h
  obtain ⟨t, h⟩ := run_handled _ _ _ h
  obtain ⟨accepted, ha, h⟩ := then_ok h
  cases accepted
  · simp only [Bool.not_false, ↓reduceIte] at h
    cases pure_okE h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  obtain ⟨one, h1, h⟩ := then_ok h
  rw [«check».«endsByResuming».eq_def] at ha
  try simp only [bind_pure] at ha
  obtain ⟨w, ha⟩ := handled_true _ _ _ _ _ (fun a x y e => by
    cases a with
    | inl a => cases e
    | inr a => exact nomatch a) ha
  obtain ⟨_, _, ok, _⟩ := then_any ha
  have fine : one.«end» ≠ .«Wrong» := by
    rw [«check».«checkTails».eq_def] at ok
    rw [«claims».«runBody».eq_def] at h1
    cases body with
    | «TBlockBody» code =>
      simp only [bind_pure] at ok h1
      obtain ⟨_, _, ok, _⟩ := then_any ok
      exact (fine_block _ _ _ _ _ _ _ _ ok _ _ _ _ _ _ h1).1
    | «TExprBody» e =>
      simp only [bind_pure] at ok h1
      obtain ⟨_, _, ok, _⟩ := then_any ok
      exact (fine_expr _ _ _ _ _ _ _ ok _ _ _ _ _ _ h1).1
  try simp only [pure_bind] at h
  cases e : one.«end» with
  | «Goes» f => rw [e] at h; dsimp only at h; cases pure_okE h
  | «Left» f => rw [e] at h; dsimp only at h; cases pure_okE h
  | «Stopped» => rw [e] at h; dsimp only at h; cases pure_okE h
  | «Wrong» => exact fine e
