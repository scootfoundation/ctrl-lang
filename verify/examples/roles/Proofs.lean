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
