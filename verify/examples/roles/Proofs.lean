import Model
set_option linter.unusedSimpArgs false
open Trellis

/-! What the check of a module's imports comes to, as plain Lean. -/

abbrev Roles := Map Text Text

def roleAt (rs : Roles) (name : Text) : Text := (rs.get name).getD (text "shell")

/-- Whether the import says what it takes from, and the role allows it. -/
def good (role : Text) (rs : Roles) (trusted : Bool) : «syntax».«Import» → Bool
  | .«Import» _ _ origin written =>
    written == roleAt rs origin &&
      (trusted || role == text "shell" || roleAt rs origin == text "pure" ||
        (role == text "state" && roleAt rs origin == text "state"))

theorem roleOf_is (rs : Roles) (name : Text) : «roles».«roleOf» rs name = pure (roleAt rs name) := by
  unfold «roles».«roleOf» roleAt
  cases rs.get name <;> rfl

theorem claimRole_is (rs : Roles) (name : Text) : «claims».«roleOf» rs name = pure (roleAt rs name) := by
  unfold «claims».«roleOf» roleAt
  cases rs.get name <;> rfl

theorem allowed_is (role : Text) (rs : Roles) (trusted : Bool) (one : «syntax».«Import») :
    «claims».«allowed» role one rs trusted = pure (good role rs trusted one) := by
  cases one with
  | «Import» line names origin written =>
    unfold «claims».«allowed» good
    simp only [claimRole_is, bind_pure, pure_bind]
    cases written == roleAt rs origin <;> cases trusted <;> cases role == text "shell" <;>
      cases roleAt rs origin == text "pure" <;> cases h : role == text "state" <;> simp [h]

theorem all_is (role : Text) (rs : Roles) (trusted : Bool) : ∀ imports : List «syntax».«Import»,
    Trellis.all (m := M) imports (fun one => do pure (← «claims».«allowed» role one rs trusted)) =
      pure (imports.all (good role rs trusted)) := by
  intro imports
  induction imports with
  | nil => simp [Trellis.all]
  | cons first rest ih =>
    simp only [allowed_is, bind_pure, pure_bind] at ih ⊢
    cases h : good role rs trusted first <;> simp [Trellis.all, h, ih]

/-! The check itself: it goes through, or it aborts. -/

section
variable {σ ε : Type} (handler : «world».«Abort».Ops σ ε) (raised : Why ε → Prop)
  (aborts : ∀ path line message (s : σ), ∃ why, raised why ∧
    (stopped (handler.«abort» path line message) : E σ ε Unit) s = some (.error why, s))

/-- `result` is that of going through where `ok`, and of an abort where not. -/
def Goes (raised : Why ε → Prop) (ok : Bool) (s : σ) (result : Option (Except (Why ε) Unit × σ)) : Prop :=
  if ok then result = some (.ok (), s) else ∃ why, raised why ∧ result = some (.error why, s)

theorem Goes.andThen {raised : Why ε → Prop} {a b : Bool} {s : σ} {x : E σ ε Unit} {f : Unit → E σ ε Unit}
    (first : Goes raised a s (x s)) (later : Goes raised b s (f () s)) : Goes raised (a && b) s ((x >>= f) s) := by
  rw [bind_run]
  cases a with
  | true =>
    simp only [Goes, ite_true] at first
    rw [first]
    simpa using later
  | false =>
    obtain ⟨why, is, first⟩ := first
    rw [first]
    exact ⟨why, is, rfl⟩

theorem lifted_bind {α β : Type} (a : α) (f : α → E σ ε β) : (liftM (pure a : M α) : E σ ε α) >>= f = f a := by
  funext s
  rfl

include aborts

theorem checkWritten_goes (path origin written other : Text) (line : Int) (s : σ) :
    Goes raised (written == other) s
      ((«roles».«checkWritten» handler path line origin written other : E σ ε Unit) s) := by
  unfold «roles».«checkWritten» Goes
  cases h : written == other
  · have differ : (written != other) = true := by simp [bne, h]
    obtain ⟨why, is, stops⟩ := aborts path line
      (((((origin ++ (text " is a ")) ++ other) ++ (text " module, not a ")) ++ written) ++ (text " one")) s
    refine ⟨why, is, ?_⟩
    simp only [List.append_assoc] at stops
    simp [differ, bind_run, stops]
  · have same : (written != other) = false := by simp [bne, h]
    simp [same, bind_run, pure_run]

theorem checkImport_goes (path role origin other : Text) (line : Int) (s : σ) :
    Goes raised (role == text "shell" || other == text "pure" || (role == text "state" && other == text "state")) s
      ((«roles».«checkImport» handler path role line origin other : E σ ε Unit) s) := by
  have stops := aborts path line (((((((text "a ") ++ role) ++ (text " module cannot import ")) ++ origin) ++
    (text ", a ")) ++ other) ++ (text " module")) s
  obtain ⟨why, is, stops⟩ := stops
  simp only [List.append_assoc] at stops
  unfold «roles».«checkImport» Goes
  cases a : role == text "shell" <;> cases b : other == text "pure" <;> cases c : role == text "state" <;>
    cases d : other == text "state" <;> simp [bind_run, pure_run] <;> exact ⟨why, is, by simp [bind_run, pure_run, stops]⟩

theorem checkImports_goes (path role : Text) (rs : Roles) (trusted : Bool) :
    ∀ (imports : List «syntax».«Import») (s : σ), Goes raised (imports.all (good role rs trusted)) s
      ((«roles».«checkImports» handler path role imports rs trusted : E σ ε Unit) s) := by
  intro imports
  induction imports with
  | nil =>
    intro s
    rw [«roles».«checkImports».eq_def]
    simp [Goes, pure_run]
  | cons first rest ih =>
    intro s
    cases first with
    | «Import» line names origin written =>
      rw [«roles».«checkImports».eq_def]
      simp only [roleOf_is, bind_pure, pure_bind, lifted_bind]
      have later : Goes raised (rest.all (good role rs trusted)) s
          (((«roles».«checkImports» handler path role rest rs trusted : E σ ε Unit) >>= fun _ => pure ()) s) := by
        simpa using ih s
      have wrote := checkWritten_goes handler raised aborts path origin written (roleAt rs origin) line s
      cases trusted with
      | true =>
        have := Goes.andThen (f := fun _ => (roles.checkImports handler path role rest rs true : E σ ε Unit))
          wrote (ih s)
        simpa [good] using this
      | false =>
        have allowed := checkImport_goes handler raised aborts path role origin (roleAt rs origin) line s
        have := Goes.andThen (f := fun _ => (roles.checkImport handler path role line origin (roleAt rs origin) : E σ ε Unit)
            >>= fun _ => (roles.checkImports handler path role rest rs false : E σ ε Unit))
          wrote (Goes.andThen (f := fun _ => (roles.checkImports handler path role rest rs false : E σ ε Unit))
            allowed (ih s))
        simpa [good, Bool.and_assoc] using this
end

theorem accepted_is (role : Text) (rs : Roles) (trusted : Bool) (imports : List «syntax».«Import») :
    «claims».«accepted» role imports rs trusted = some (.ok (imports.all (good role rs trusted))) := by
  unfold «claims».«accepted»
  have aborts : ∀ (path : Text) (line : Int) (message : Text) (s : Unit × Unit),
      ∃ why : Why (Empty ⊕ ((Text × (Int × (Text × Unit))) ⊕ Empty)), (∃ v, why = .raised (.inr (.inl v))) ∧
        (stopped (({ «abort» := fun path line message => throw (Why.raised (Sum.inr (Sum.inl (path, line, message, ())))) } :
          «world».«Abort».Ops (Unit × Unit) (Empty ⊕ ((Text × (Int × (Text × Unit))) ⊕ Empty))).«abort» path line message) :
          E (Unit × Unit) (Empty ⊕ ((Text × (Int × (Text × Unit))) ⊕ Empty)) Unit) s = some (.error why, s) :=
    fun path line message s => ⟨_, ⟨(path, line, message, ()), rfl⟩, rfl⟩
  have goes := checkImports_goes _ _ aborts (text "") role rs trusted imports ((), ())
  unfold Trellis.run Trellis.handling
  cases all : imports.all (good role rs trusted) with
  | true =>
    rw [all] at goes
    simp only [Goes, ite_true] at goes
    simp only [ExceptT.run, ExceptT.mk, bind_run, goes, Option.bind_some]
    rfl
  | false =>
    rw [all] at goes
    obtain ⟨why, ⟨v, is⟩, goes⟩ := goes
    subst is
    simp only [ExceptT.run, ExceptT.mk, bind_run, goes, Option.bind_some]
    rfl

theorem Proof.«claims».«importsObeyRoles».always : Claim.«claims».«importsObeyRoles».always := by
  intro role imports rs trusted _
  unfold «claims».«importsObeyRoles»
  rw [accepted_is, all_is]
  simp [ok_bind]
  show some (Except.ok _) = some (Except.ok true)
  simp

/-! What the check of a module's exports comes to. -/

theorem lift_eq {σ ε α : Type} {x : M α} {a : α} {s t : σ} (h : (liftM x : E σ ε α) s = some (.ok a, t)) :
    x = some (.ok a) := by
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r => cases r <;> cases h <;> rfl

theorem then_ok {σ ε α β : Type} {x : E σ ε α} {f : α → E σ ε β} {s t : σ} {b : β}
    (h : (x >>= f) s = some (.ok b, t)) : ∃ a u, x s = some (.ok a, u) ∧ f a u = some (.ok b, t) := by
  rw [bind_run] at h
  cases e : x s with
  | none => rw [e] at h; cases h
  | some q =>
    obtain ⟨r, u⟩ := q
    rw [e] at h
    cases r with
    | ok a => exact ⟨a, u, rfl, h⟩
    | error why => cases h

abbrev World := («record cases effects kinds order scopes types values» (Trellis.Map Trellis.Text (List («record fields index name union» (List «shapes».«Type») Int Trellis.Text Trellis.Text))) (Trellis.Map Trellis.Text («record id isExternal name operations params» Trellis.Text Bool Trellis.Text (List («record index kind name params result typeParams» Int Trellis.Text Trellis.Text (List «shapes».«Type») «shapes».«Type» (List Trellis.Text))) (List Trellis.Text))) (Trellis.Map Trellis.Text (List Bool)) (List Trellis.Text) (Trellis.Map Trellis.Text («record exported home isTrusted line own ownEffects ownTypes ownValues path visible» («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)) Trellis.Text Bool Int («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)) (List Trellis.Text) (List Trellis.Text) (List Trellis.Text) Trellis.Text («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)))) (Trellis.Map Trellis.Text («record body home id line name params» «syntax».«TypeBody» Trellis.Text Trellis.Text Int Trellis.Text (List Trellis.Text))) (Trellis.Map Trellis.Text («record annotation effectParams home id isFunction line name typeParams value valueLine» (Option «shapes».«Type») (List Trellis.Text) Trellis.Text Trellis.Text Bool Int Trellis.Text (List Trellis.Text) «syntax».«Expr» Int)))
abbrev Scope := («record exported home isTrusted line own ownEffects ownTypes ownValues path visible» («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)) Trellis.Text Bool Int («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)) (List Trellis.Text) (List Trellis.Text) (List Trellis.Text) Trellis.Text («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)))
abbrev Exported := («record found line name» «shapes».«Type» Int Trellis.Text)
abbrev Ty := «shapes».«Type»
abbrev Seen := Map Text Bool
abbrev Ran := Unit × Unit
abbrev Raised := Empty ⊕ ((Text × (Int × (Text × Unit))) ⊕ Empty)
abbrev Step := «claims».«Step»

/-- The handler the claim gives, under which no type variable is filled in. -/
def unfilled : «types».«Types».Ops Ran Raised :=
  { «newVar» := (fun _ => do return (0 : Int)), «variables» := (fun _ => do return (0 : Int)),
    «variable» := (fun _ => do return («record allowed bound».mk ([] : List Text) (none : Option Ty))),
    «setVariable» := (fun _ _ => do return ()), «newMeta» := (fun _ => do return (0 : Int)),
    «meta» := (fun _ => do return []), «setMeta» := (fun _ _ => do return ()), «metaGiven» := (fun _ => do return []), «setMetaGiven» := (fun _ _ => do return ()) }

theorem prune_is (t : Ty) : («types».«prune» unfilled t : E Ran Raised Ty) = pure t := by
  rw [«types».«prune».eq_def]
  cases t <;> try rfl
  simp only [unfilled, pure_bind, bind_pure]
  rw [«types».«followed».eq_def]

/-- A check that gives a value. -/
def Gives {α : Type} (x : E Ran Raised α) (a : α) : Prop := ∃ s t, x s = some (.ok a, t)

theorem gives_bind {α β : Type} {x : E Ran Raised α} {f : α → E Ran Raised β} {b : β}
    (h : Gives (x >>= f) b) : ∃ a, Gives x a ∧ Gives (f a) b := by
  obtain ⟨s, t, h⟩ := h
  obtain ⟨a, u, one, two⟩ := then_ok h
  exact ⟨a, ⟨s, u, one⟩, ⟨u, t, two⟩⟩

theorem gives_pure {α : Type} {a b : α} (h : Gives (pure a : E Ran Raised α) b) : a = b := by
  obtain ⟨s, t, h⟩ := h
  rw [pure_run] at h
  cases h
  rfl

theorem gives_lift {α : Type} {x : M α} {a : α} (h : Gives (liftM x : E Ran Raised α) a) : x = some (.ok a) := by
  obtain ⟨s, t, h⟩ := h
  exact lift_eq h

/-- Looking through the type finds no effect. -/
def Clear (w : World) (t : Ty) (seen : Seen) : Prop :=
  Gives («roles».«mentioned» unfilled w t seen : E Ran Raised (Option Text)) none

def cases_ (w : World) (name : Text) := (w.«cases».get name).getD []

theorem casesOf_is (w : World) (name : Text) : «world».«casesOf» w name = pure (cases_ w name) := by
  unfold «world».«casesOf» cases_
  cases w.«cases».get name <;> rfl

theorem fieldsOf_has (w : World) (name : Text) (fields : List Ty)
    (run : «roles».«fieldsOf» (cases_ w name) = some (.ok fields)) :
    ∀ one ∈ cases_ w name, ∀ t ∈ one.«fields», t ∈ fields := by
  have is : ∀ (list : List _) (start : List Ty),
      Trellis.fold (m := M) list start (fun found_ one_ => do
        pure (found_ ++ («record fields index name union».«fields» one_))) =
      pure (start ++ list.flatMap (fun (one : «record fields index name union» (List Ty) Int Text Text) => one.«fields»)) := by
    intro list
    induction list with
    | nil => intro start; simp [Trellis.fold]
    | cons first rest ih =>
      intro start
      simp only [Trellis.fold] at ih ⊢
      simp [List.foldlM_cons, ih]
  unfold «roles».«fieldsOf» at run
  simp only [is, List.nil_append, bind_pure, pure_bind, pure_ok] at run
  subst run
  intro one inOne t inT
  exact List.mem_flatMap.mpr ⟨one, inOne, inT⟩

theorem map_is {α β : Type} (f : α → M β) (g : α → β) (same : ∀ a, f a = pure (g a)) (list : List α) :
    Trellis.map (m := M) list f = pure (list.map g) := by
  unfold Trellis.map
  induction list with
  | nil => rw [List.mapM_nil]; rfl
  | cons a rest ih => rw [List.mapM_cons, same a, ih]; rfl

/-- No name in the list has a module's name in front. -/
def Plain (names : List Text) : Prop := ∀ n ∈ names, «util».«hasDot» n = some (.ok false)

theorem firstDotted_none : ∀ names : List Text, «roles».«firstDotted» names = some (.ok none) → Plain names := by
  intro names
  induction names with
  | nil => intro _ n h; cases h
  | cons first rest ih =>
    intro run n inside
    rw [«roles».«firstDotted».eq_def] at run
    simp only [bind_pure, pure_bind] at run
    obtain ⟨found, dot, run⟩ := (bind_ok _ _ _).mp run
    rw [«roles».«pick».eq_def] at run
    cases found with
    | true => simp [pure_ok] at run
    | false =>
      simp only [Bool.false_eq_true, if_false, bind_pure, pure_bind] at run
      cases inside with
      | head => exact dot
      | tail _ inside => exact ih run n inside

def Quiet : «shapes».«Effects» → Prop
  | .«Effects» passed held _ _ => Plain (passed ++ held)

theorem named_none (e : «shapes».«Effects») (run : «roles».«named» e = some (.ok none)) : Quiet e := by
  cases e with
  | «Effects» passed held metas args =>
    unfold «roles».«named» at run
    simp only [bind_pure, pure_bind] at run
    exact firstDotted_none _ run

theorem firstIn_none (w : World) (seen : Seen) : ∀ types : List Ty,
    Gives («roles».«firstIn» unfilled w types seen : E Ran Raised (Option Text)) none →
    ∀ t ∈ types, Clear w t seen := by
  intro types
  induction types with
  | nil => intro _ t h; cases h
  | cons first rest ih =>
    intro run t inside
    rw [«roles».«firstIn».eq_def] at run
    simp only [bind_pure, pure_bind] at run
    obtain ⟨found, one, run⟩ := gives_bind run
    cases found with
    | some name => have := gives_pure run; cases this
    | none =>
      simp only [bind_pure, pure_bind] at run
      cases inside with
      | head => exact one
      | tail _ inside => exact ih run t inside

def QuietArg (w : World) (seen : Seen) : «shapes».«Argument» → Prop
  | .«ArgumentType» t => Clear w t seen
  | .«ArgumentEffects» e => Quiet e

theorem inArguments_none (w : World) (seen : Seen) : ∀ args : List «shapes».«Argument»,
    Gives («roles».«inArguments» unfilled w args seen : E Ran Raised (Option Text)) none →
    ∀ a ∈ args, QuietArg w seen a := by
  intro args
  induction args with
  | nil => intro _ a h; cases h
  | cons first rest ih =>
    intro run a inside
    rw [«roles».«inArguments».eq_def] at run
    simp only [bind_pure, pure_bind] at run
    obtain ⟨found, one, run⟩ := gives_bind run
    cases found with
    | some name => have := gives_pure run; cases this
    | none =>
      simp only [bind_pure, pure_bind] at run
      cases inside with
      | head =>
        rw [«roles».«inArgument».eq_def] at one
        cases first with
        | «ArgumentType» t => simpa [QuietArg, Clear] using one
        | «ArgumentEffects» e =>
          simp only [bind_pure, pure_bind] at one
          exact named_none e (gives_lift one)
      | tail _ inside => exact ih run a inside

theorem clear_fun (w : World) (seen : Seen) (params : List Ty) (result : Ty) (e : «shapes».«Effects»)
    (h : Clear w (.«TFun» params result e) seen) :
    Quiet e ∧ ∀ t ∈ params ++ [result], Clear w t seen := by
  unfold Clear at h
  rw [«roles».«mentioned».eq_def] at h
  simp only [prune_is, pure_bind, bind_pure] at h
  obtain ⟨found, one, h⟩ := gives_bind h
  cases found with
  | some name => have := gives_pure h; cases this
  | none =>
    simp only [bind_pure, pure_bind] at h
    exact ⟨named_none e (gives_lift one), firstIn_none w seen _ h⟩

theorem clear_record (w : World) (seen : Seen) (fields : List «shapes».«Field»)
    (h : Clear w (.«TRecord» fields) seen) :
    ∀ name t, «shapes».«Field».«Field» name t ∈ fields → Clear w t seen := by
  unfold Clear at h
  rw [«roles».«mentioned».eq_def] at h
  have types : ∀ l : List «shapes».«Field»,
      Trellis.map (m := E Ran Raised) l (fun a0 => do pure (← «roles».«fieldType» a0)) =
        pure (l.map (fun | .«Field» _ t => t)) := by
    intro l
    induction l with
    | nil => simp [Trellis.map]
    | cons first rest ih =>
      cases first
      simp only [Trellis.map] at ih ⊢
      rw [List.mapM_cons, ih]
      have one : ∀ (x : Text) (y : Ty), (liftM («roles».«fieldType» (.«Field» x y)) : E Ran Raised Ty) = pure y := by
        intro x y; funext s; simp [«roles».«fieldType»]; rfl
      rw [one]
      simp
  simp only [prune_is, pure_bind, bind_pure] at h types
  rw [types, pure_bind] at h
  intro name t inside
  exact firstIn_none w seen _ h t (List.mem_map.mpr ⟨_, inside, rfl⟩)

theorem clear_con (w : World) (seen : Seen) (name : Text) (args : List «shapes».«Argument»)
    (h : Clear w (.«TCon» name args) seen) :
    (∀ a ∈ args, QuietArg w seen a) ∧
      (seen.get name = none → ∀ one ∈ cases_ w name, ∀ t ∈ one.«fields», Clear w t (seen.set name true)) := by
  unfold Clear at h
  rw [«roles».«mentioned».eq_def] at h
  simp only [prune_is, pure_bind, bind_pure] at h
  rw [«roles».«inConstructor».eq_def] at h
  obtain ⟨found, one, h⟩ := gives_bind h
  cases found with
  | some name => have := gives_pure h; cases this
  | none =>
    refine ⟨inArguments_none w seen _ one, fun unseen c inC t inT => ?_⟩
    simp only [unseen, pure_bind, bind_pure] at h
    obtain ⟨found', asked, h⟩ := gives_bind h
    have asked := gives_lift asked
    rw [casesOf_is, pure_ok] at asked
    subst asked
    obtain ⟨fields, made, h⟩ := gives_bind h
    exact firstIn_none w _ _ h t (fieldsOf_has w name fields (gives_lift made) c inC t inT)

/-! Paths through a type. -/

def typeAt (types : List Ty) (i : Int) : Option Ty := if i < 0 then none else types[i.toNat]?

def part (from_ : Ty) (i : Int) : Option Ty :=
  match from_ with
  | .«TFun» params result _ => if i == Trellis.length params then some result else typeAt params i
  | .«TRecord» fields => if i < 0 then none else (fields[i.toNat]?).map (fun | .«Field» _ t => t)
  | .«TCon» _ args =>
    if i < 0 then none else
      match args[i.toNat]? with
      | some (.«ArgumentType» t) => some t
      | _ => none
  | _ => none

def inCase (w : World) (name : Text) (c f : Int) : Option Ty :=
  if c < 0 then none else
    match (cases_ w name)[c.toNat]? with
    | some one => typeAt one.«fields» f
    | none => none

def step (w : World) (from_ : Ty) : Step → Option Ty
  | .«Part» i => part from_ i
  | .«CaseField» c f =>
    match from_ with
    | .«TCon» name _ => inCase w name c f
    | _ => none

def follow (w : World) (from_ : Ty) : List Step → Option Ty
  | [] => some from_
  | first :: rest => (step w from_ first).bind (fun next => follow w next rest)

theorem follow_append (w : World) (more : List Step) : ∀ (path : List Step) (t : Ty),
    follow w t (path ++ more) = (follow w t path).bind (fun u => follow w u more) := by
  intro path
  induction path with
  | nil => intro t; rfl
  | cons first rest ih =>
    intro t
    simp only [List.cons_append, follow]
    cases step w t first <;> simp [ih]

/-- The type names an effect itself. -/
def Bad : Ty → Prop
  | .«TFun» _ _ e => ¬ Quiet e
  | .«TCon» _ args => ∃ e, «shapes».«Argument».«ArgumentEffects» e ∈ args ∧ ¬ Quiet e
  | _ => False

theorem typeAt_mem (types : List Ty) (i : Int) (t : Ty) (h : typeAt types i = some t) : t ∈ types := by
  unfold typeAt at h
  split at h
  · cases h
  · exact List.mem_of_getElem? h

/-- The path goes into a case of a union that is in `seen`. -/
def Enters (w : World) (t : Ty) (seen : Seen) (path : List Step) : Prop :=
  ∃ pre c f post name args, path = pre ++ .«CaseField» c f :: post ∧
    follow w t pre = some (.«TCon» name args) ∧ seen.get name ≠ none

theorem enters_cons (w : World) (t next : Ty) (seen : Seen) (first : Step) (rest : List Step)
    (to_ : step w t first = some next) (h : Enters w next seen rest) : Enters w t seen (first :: rest) := by
  obtain ⟨pre, c, f, post, name, args, is, goes, known⟩ := h
  refine ⟨first :: pre, c, f, post, name, args, by simp [is], ?_, known⟩
  simp [follow, to_, goes]

/-- A path from a type found clear to one that names an effect goes through a
union already looked into. -/
theorem clear_enters (w : World) : ∀ (n : Nat) (path : List Step), path.length ≤ n →
    ∀ (t u : Ty) (seen : Seen), Clear w t seen → follow w t path = some u → Bad u → Enters w t seen path := by
  intro n
  induction n with
  | zero =>
    intro path short t u seen clear goes bad
    have : path = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    cases goes
    exfalso
    cases t with
    | «TFun» params result e => exact bad (clear_fun w seen _ _ _ clear).1
    | «TCon» name args =>
      obtain ⟨e, inside, loud⟩ := bad
      exact loud ((clear_con w seen _ _ clear).1 _ inside)
    | _ => exact bad.elim
  | succ n more =>
    intro path short t u seen clear goes bad
    cases path with
    | nil => exact more [] (by simp) t u seen clear goes bad
    | cons first rest =>
      have shorter : rest.length ≤ n := by simpa using short
      simp only [follow] at goes
      cases to_ : step w t first with
      | none => rw [to_] at goes; cases goes
      | some next =>
        rw [to_] at goes
        simp only [Option.bind_some] at goes
        have through : Clear w next seen → Enters w t seen (first :: rest) := fun clear' =>
          enters_cons w t next seen first rest to_ (more rest shorter next u seen clear' goes bad)
        cases first with
        | «Part» i =>
          apply through
          simp only [step, part] at to_
          cases t with
          | «TFun» params result e =>
            have all := (clear_fun w seen _ _ _ clear).2
            simp only at to_
            split at to_
            · cases to_; exact all _ (by simp)
            · exact all _ (List.mem_append_left _ (typeAt_mem _ _ _ to_))
          | «TRecord» fields =>
            simp only at to_
            split at to_
            · cases to_
            · cases e : fields[i.toNat]? with
              | none => rw [e] at to_; cases to_
              | some field =>
                rw [e] at to_
                cases field with
                | «Field» name ty =>
                  cases to_
                  exact clear_record w seen _ clear name _ (List.mem_of_getElem? e)
          | «TCon» name args =>
            simp only at to_
            split at to_
            · cases to_
            · split at to_
              · rename_i ty e
                cases to_
                exact (clear_con w seen _ _ clear).1 _ (List.mem_of_getElem? e)
              · cases to_
          | _ => cases to_
        | «CaseField» c f =>
          cases t with
          | «TCon» name args =>
            cases unseen : seen.get name with
            | some b =>
              exact ⟨[], c, f, rest, name, args, rfl, rfl, by simp [unseen]⟩
            | none =>
              have inner : Clear w next (seen.set name true) := by
                simp only [step, inCase] at to_
                split at to_
                · cases to_
                · split at to_
                  · rename_i one e
                    exact (clear_con w seen _ _ clear).2 unseen one (List.mem_of_getElem? e) _
                      (typeAt_mem _ _ _ to_)
                  · cases to_
              obtain ⟨pre, c', f', post, name', args', is, reaches, known⟩ :=
                more rest shorter next u _ inner goes bad
              by_cases same : name' = name
              · subst same
                have again : follow w (.«TCon» name' args) (.«CaseField» c' f' :: post) = some u := by
                  have whole := goes
                  rw [is, follow_append, reaches] at whole
                  exact whole
                have short' : («claims».«Step».«CaseField» c' f' :: post).length ≤ n := by
                  have := congrArg List.length is
                  simp at this ⊢
                  omega
                obtain ⟨pre2, c2, f2, post2, name2, args2, is2, reaches2, known2⟩ :=
                  more _ short' _ u seen clear again bad
                cases pre2 with
                | nil =>
                  cases reaches2
                  exact absurd unseen known2
                | cons head tail =>
                  simp only [List.cons_append, List.cons.injEq] at is2
                  obtain ⟨headIs, postIs⟩ := is2
                  subst headIs
                  refine ⟨.«CaseField» c f :: (pre ++ .«CaseField» c' f' :: tail), c2, f2, post2, name2, args2,
                    by simp [is, postIs], ?_, known2⟩
                  have to' : follow w next pre = some (.«TCon» name' args') := reaches
                  simp only [follow, to_, Option.bind_some, follow_append, to']
                  exact reaches2
              · refine enters_cons w _ next seen _ rest to_ ⟨pre, c', f', post, name', args', is, reaches, ?_⟩
                simpa [Map.get_set_other, same, Ne.symm same] using known
          | _ => cases to_


/-! The claim's own walk is the one above. -/

theorem index_of {α : Type} (list : List α) (n : Nat) (v : α) (h : list[n]? = some v) :
    Trellis.index list (n : Int) = some (.ok v) := by
  unfold Trellis.index
  have : ¬ (n : Int) < 0 := by omega
  simp [this, h]
  rfl

theorem index_at {α : Type} (list : List α) (i : Int) (low : ¬ i < 0) (high : ¬ i ≥ Trellis.length list) :
    ∃ v, list[i.toNat]? = some v ∧ Trellis.index list i = some (.ok v) := by
  have small : i.toNat < list.length := by
    unfold Trellis.length at high
    simp only [Int.ofNat_eq_natCast] at high
    omega
  refine ⟨list[i.toNat], List.getElem?_eq_getElem small, ?_⟩
  unfold Trellis.index
  simp [low, List.getElem?_eq_getElem small]
  rfl

theorem beyond {α : Type} (list : List α) (i : Int) (h : i ≥ Trellis.length list) : list[i.toNat]? = none := by
  apply List.getElem?_eq_none
  unfold Trellis.length at h
  simp only [Int.ofNat_eq_natCast] at h
  omega

theorem add_ok (a b c : Int) (h : Trellis.add a b = some (.ok c)) : c = a + b := by
  unfold Trellis.add Trellis.checked at h
  split at h
  · rw [pure_ok] at h; omega
  · exact absurd h nofun

theorem typeAt_is (types : List Ty) (i : Int) : «claims».«typeAt» types i = pure (typeAt types i) := by
  unfold «claims».«typeAt» typeAt
  by_cases low : i < 0
  · simp [low]
  by_cases high : i ≥ Trellis.length types
  · simp [low, high, beyond types i high]
  · obtain ⟨v, at_, is⟩ := index_at types i low high
    simp [low, high, at_, is, ok_bind]
    rfl

theorem part_is (t : Ty) (i : Int) : «claims».«part» t i = pure (part t i) := by
  unfold «claims».«part» part
  cases t with
  | «TFun» params result e =>
    cases h : i == Trellis.length params <;> simp [h, typeAt_is]
  | «TRecord» fields =>
    by_cases low : i < 0
    · simp [low]
    by_cases high : i ≥ Trellis.length fields
    · simp [low, high, beyond fields i high]
    · obtain ⟨v, at_, is⟩ := index_at fields i low high
      cases v
      simp [low, high, at_, is, ok_bind]
  | «TCon» name args =>
    by_cases low : i < 0
    · simp [low]
    by_cases high : i ≥ Trellis.length args
    · simp [low, high, beyond args i high]
    · obtain ⟨v, at_, is⟩ := index_at args i low high
      cases v <;> simp [low, high, at_, is, ok_bind] <;> rfl
  | _ => simp

theorem step_is (w : World) (t : Ty) (s : Step) : «claims».«step» w t s = pure (step w t s) := by
  unfold «claims».«step» step
  cases s with
  | «Part» i => simp [part_is]
  | «CaseField» c f =>
    cases t with
    | «TCon» name args =>
      simp only [casesOf_is, pure_bind, bind_pure]
      unfold «claims».«caseField» inCase
      by_cases low : c < 0
      · simp [low]
      by_cases high : c ≥ Trellis.length (cases_ w name)
      · simp [low, high, beyond (cases_ w name) c high]
      · obtain ⟨v, at_, is⟩ := index_at (cases_ w name) c low high
        simp [low, high, at_, is, ok_bind, typeAt_is]
        rfl
    | _ => simp

theorem follow_is (w : World) (path : List Step) (t : Ty) (n : Nat) (r : Option Ty)
    (run : «claims».«follow» w t path n = some (.ok r)) : r = follow w t (path.drop n) := by
  induction k : path.length - n generalizing n t with
  | zero =>
    have high : (n : Int) ≥ Trellis.length path := by
      unfold Trellis.length
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [«claims».«follow».eq_def] at run
    have low : ¬ (n : Int) < 0 := by omega
    simp [low, high, pure_ok] at run
    rw [List.drop_eq_nil_of_le (by omega)]
    exact run.symm
  | succ k more =>
    have small : n < path.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length path := by
      unfold Trellis.length
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [«claims».«follow».eq_def] at run
    simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of path n _ (List.getElem?_eq_getElem small), ok_bind, step_is] at run
    rw [List.drop_eq_getElem_cons small]
    simp only [follow]
    cases to_ : step w t path[n] with
    | none =>
      rw [to_] at run
      simp only [pure_ok] at run
      exact run.symm
    | some next =>
      rw [to_] at run
      simp only [bind_pure, pure_bind] at run
      obtain ⟨n', add, rest⟩ := (bind_ok _ _ _).mp run
      have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
      subst this
      exact more next (n + 1) rest (by omega)

theorem someDotted_true (names : List Text) (n : Nat) (run : «claims».«someDotted» names n = some (.ok true)) :
    ∃ name ∈ names, «util».«hasDot» name = some (.ok true) := by
  induction k : names.length - n generalizing n with
  | zero =>
    have high : (n : Int) ≥ Trellis.length names := by
      unfold Trellis.length
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [«claims».«someDotted».eq_def] at run
    simp [high, pure_ok] at run
  | succ k more =>
    have small : n < names.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length names := by
      unfold Trellis.length
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [«claims».«someDotted».eq_def] at run
    simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of names n _ (List.getElem?_eq_getElem small), ok_bind] at run
    obtain ⟨dot, asked, run⟩ := (bind_ok _ _ _).mp run
    cases dot with
    | true => exact ⟨_, List.getElem_mem small, asked⟩
    | false =>
      simp only [Bool.false_eq_true, if_false, bind_pure, pure_bind] at run
      obtain ⟨n', add, rest⟩ := (bind_ok _ _ _).mp run
      have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
      subst this
      exact more (n + 1) rest (by omega)

theorem dotted_true (e : «shapes».«Effects») (run : «claims».«dotted» e = some (.ok true)) : ¬ Quiet e := by
  intro quiet
  cases e with
  | «Effects» passed held metas args =>
    unfold «claims».«dotted» at run
    simp only [bind_pure, pure_bind] at run
    have none_ : ∀ names : List Text, (∀ n ∈ names, n ∈ passed ++ held) →
        «claims».«someDotted» names 0 = some (.ok true) → False := by
      intro names inside h
      obtain ⟨name, mem, dot⟩ := someDotted_true names 0 h
      have := quiet name (inside name mem)
      rw [this] at dot
      cases dot
    obtain ⟨first, one, run⟩ := (bind_ok _ _ _).mp run
    cases first with
    | true => exact none_ passed (fun n h => List.mem_append_left _ h) one
    | false =>
      simp only [Bool.false_eq_true, if_false, bind_pure, pure_bind] at run
      exact none_ held (fun n h => List.mem_append_right _ h) run

theorem anyDotted_true (args : List «shapes».«Argument») (n : Nat)
    (run : «claims».«anyDotted» args n = some (.ok true)) :
    ∃ e, «shapes».«Argument».«ArgumentEffects» e ∈ args ∧ ¬ Quiet e := by
  induction k : args.length - n generalizing n with
  | zero =>
    have high : (n : Int) ≥ Trellis.length args := by
      unfold Trellis.length
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [«claims».«anyDotted».eq_def] at run
    simp [high, pure_ok] at run
  | succ k more =>
    have small : n < args.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length args := by
      unfold Trellis.length
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [«claims».«anyDotted».eq_def] at run
    simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of args n _ (List.getElem?_eq_getElem small), ok_bind] at run
    obtain ⟨here, asked, run⟩ := (bind_ok _ _ _).mp run
    cases here with
    | true =>
      cases e : args[n] with
      | «ArgumentType» t => rw [e] at asked; simp [pure_ok] at asked
      | «ArgumentEffects» effects =>
        rw [e] at asked
        simp only [bind_pure, pure_bind] at asked
        exact ⟨effects, e ▸ List.getElem_mem small, dotted_true _ asked⟩
    | false =>
      simp only [Bool.false_eq_true, if_false, bind_pure, pure_bind] at run
      obtain ⟨n', add, rest⟩ := (bind_ok _ _ _).mp run
      have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
      subst this
      exact more (n + 1) rest (by omega)

theorem namesEffect_true (t : Ty) (run : «claims».«namesEffect» t = some (.ok true)) : Bad t := by
  unfold «claims».«namesEffect» at run
  cases t with
  | «TFun» params result e =>
    simp only [bind_pure, pure_bind] at run
    exact dotted_true e run
  | «TCon» name args =>
    simp only [bind_pure, pure_bind] at run
    exact anyDotted_true args 0 run
  | _ => simp [pure_ok] at run

/-! What an accepted module has passed. -/

/-- The handler the claim gives for a refusal. -/
def refusing : «world».«Abort».Ops Ran Raised :=
  { «abort» := fun path line message => throw (Why.raised (Sum.inr (Sum.inl (path, line, message, ())))) }

theorem refused (path : Text) (line : Int) (message : Text) :
    ¬ Gives (Trellis.stopped (refusing.«abort» path line message) : E Ran Raised Unit) () := by
  intro ⟨s, t, h⟩
  cases h

theorem refuse_never (scope : Scope) (role : Text) (line : Int) (name effect : Text) :
    ¬ Gives («roles».«refuse» refusing scope role line name effect : E Ran Raised Unit) () := by
  intro h
  unfold «roles».«refuse» at h
  obtain ⟨short, _, h⟩ := gives_bind h
  obtain ⟨_, stops, _⟩ := gives_bind h
  exact refused _ _ _ stops

theorem checkNames_passed (w : World) (scope : Scope) (role : Text) : ∀ offered : List «syntax».«Name»,
    Gives («roles».«checkNames» unfilled refusing w scope role offered : E Ran Raised Unit) () →
    ∀ line name, «syntax».«Name».«Name» line name ∈ offered → scope.«own».«effects».get name = none := by
  intro offered
  induction offered with
  | nil => intro _ line name h; cases h
  | cons first rest ih =>
    intro run line name inside
    rw [«roles».«checkNames».eq_def] at run
    cases first with
    | «Name» line' name' =>
      simp only [bind_pure, pure_bind] at run
      obtain ⟨_, one, run⟩ := gives_bind run
      cases inside with
      | head =>
        rw [«roles».«checkName».eq_def] at one
        cases found : scope.«own».«effects».get name with
        | none => rfl
        | some x =>
          rw [found] at one
          simp only [bind_pure, pure_bind] at one
          obtain ⟨_, stops, _⟩ := gives_bind one
          exact absurd stops (refused _ _ _)
      | tail _ inside =>
        obtain ⟨_, later, _⟩ := gives_bind run
        exact ih later line name inside

theorem checkValues_passed (w : World) (scope : Scope) (role : Text) : ∀ values : List Exported,
    Gives («roles».«checkValues» unfilled refusing w scope role values : E Ran Raised Unit) () →
    ∀ v ∈ values, Clear w v.«found» Map.empty := by
  intro values
  induction values with
  | nil => intro _ v h; cases h
  | cons first rest ih =>
    intro run v inside
    rw [«roles».«checkValues».eq_def] at run
    simp only [bind_pure, pure_bind] at run
    obtain ⟨found, one, run⟩ := gives_bind run
    cases found with
    | some effect =>
      simp only [bind_pure, pure_bind] at run
      obtain ⟨_, stops, _⟩ := gives_bind run
      exact absurd stops (refuse_never _ _ _ _ _)
    | none =>
      simp only [bind_pure, pure_bind] at run
      cases inside with
      | head => exact one
      | tail _ inside =>
        obtain ⟨_, later, _⟩ := gives_bind run
        exact ih later v inside

theorem accepted_passed (w : World) (scope : Scope) (role : Text) (offered : List «syntax».«Name»)
    (values : List Exported) (run : «claims».«exportsAccepted» w scope role offered values = some (.ok true)) :
    Gives («roles».«checkExports» unfilled refusing w scope role offered values : E Ran Raised Unit) () := by
  unfold «claims».«exportsAccepted» Trellis.run Trellis.handling at run
  cases went : («roles».«checkExports» unfilled refusing w scope role offered values : E Ran Raised Unit) ((), ()) with
  | none =>
    simp only [unfilled, refusing] at went
    simp only [ExceptT.run, ExceptT.mk, bind_run, went] at run
    cases run
  | some q =>
    obtain ⟨r, t⟩ := q
    cases r with
    | ok u => exact ⟨_, t, went⟩
    | error why =>
      simp only [unfilled, refusing] at went
      simp only [ExceptT.run, ExceptT.mk, bind_run, went, Option.bind_some] at run
      cases why with
      | stop why => cases run
      | raised what =>
        rcases what with impossible | what | impossible
        · exact impossible.elim
        · cases run
        · exact impossible.elim

theorem Proof.«claims».«exportsLetOutNoEffect».holds : Claim.«claims».«exportsLetOutNoEffect».holds := by
  intro w scope role offered values which path _ _ claim
  unfold «claims».«exportsLetOutNoEffect» at claim
  cases shell : role == text "shell" with
  | true => rw [shell] at claim; simp [pure_ok] at claim
  | false =>
    rw [shell] at claim
    simp only [Bool.false_eq_true, if_false, pure_bind, bind_pure] at claim
    obtain ⟨accepted, ran, claim⟩ := (bind_ok _ _ _).mp claim
    cases accepted with
    | false => simp [pure_ok] at claim
    | true =>
      have passed := accepted_passed _ _ _ _ _ ran
      unfold «roles».«checkExports» at passed
      have differs : (role != text "shell") = true := by simp [bne, shell]
      simp only [differs, if_true, bind_pure, pure_bind] at passed
      obtain ⟨_, names, passed⟩ := gives_bind passed
      obtain ⟨_, values_, _⟩ := gives_bind passed
      have names := checkNames_passed w scope role _ names
      have clear := checkValues_passed w scope role _ values_
      have none_effect : Trellis.all (m := M) offered (fun one_ => do
          pure (← «claims».«isNoEffect» scope one_)) = pure true := by
        have : ∀ l : List «syntax».«Name», (∀ x ∈ l, x ∈ offered) →
            Trellis.all (m := M) l (fun one_ => do pure (← «claims».«isNoEffect» scope one_)) = pure true := by
          intro l
          induction l with
          | nil => intro _; simp [Trellis.all]
          | cons first rest ih =>
            intro inside
            have one : «claims».«isNoEffect» scope first = pure true := by
              have mem := inside first (by simp)
              cases first with
              | «Name» line name =>
                unfold «claims».«isNoEffect»
                simp [names line name mem]
            have later := ih (fun x h => inside x (List.mem_cons_of_mem _ h))
            simp only [Trellis.all, bind_pure] at later ⊢
            simp [List.allM, one, later]
        exact this offered (fun _ h => h)
      simp only [Bool.not_true, Bool.false_eq_true, if_false, none_effect, pure_bind] at claim
      by_cases low : which < 0
      · simp [low, pure_ok] at claim
      by_cases high : which ≥ Trellis.length values
      · simp [low, high, pure_ok] at claim
      obtain ⟨v, at_, is⟩ := index_at values which low high
      simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure, is, ok_bind] at claim
      obtain ⟨reached, followed, claim⟩ := (bind_ok _ _ _).mp claim
      have followed : reached = follow w v.«found» path := by
        simpa using follow_is w path v.«found» 0 reached followed
      cases reached with
      | none => simp [pure_ok] at claim
      | some u =>
        simp only [bind_pure, pure_bind] at claim
        obtain ⟨loud, named, claim⟩ := (bind_ok _ _ _).mp claim
        rw [pure_ok] at claim
        cases loud with
        | false => cases claim
        | true =>
          have into := clear_enters w _ path (Nat.le_refl _) v.«found» u Map.empty
            (clear v (List.mem_of_getElem? at_)) followed.symm (namesEffect_true u named)
          obtain ⟨_, _, _, _, name, _, _, _, known⟩ := into
          exact absurd (Map.get_empty name) known
