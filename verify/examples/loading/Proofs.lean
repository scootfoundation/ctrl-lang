import Model
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Trellis

/-!
`load` visits a module's imports before it adds the module to the order. The parts,
in order: what it is for an order to be right; what a run of the four functions that
call each other can have done; and the claim.
-/

abbrev Pair := «check».«Pair»
abbrev Import := «syntax».«Import»
abbrev Found := «record done order» (Trellis.Map Trellis.Text Bool) (List Pair)

def nameOf : Pair → Text
  | .«Pair» (.«Module» _ _ name _ _ _ _) _ => name

def importsOf : Pair → List Import
  | .«Pair» (.«Module» _ _ _ _ imports _ _) _ => imports

def originOf : Import → Text
  | .«Import» _ _ origin _ => origin

abbrev names (order : List Pair) : List Text := order.map nameOf

/-- Each module is new, and imports only what came before it. -/
def Sorted : List Text → List Pair → Prop
  | _, [] => True
  | seen, one :: rest =>
    nameOf one ∉ seen ∧ (∀ i ∈ importsOf one, originOf i ∈ seen) ∧ Sorted (seen ++ [nameOf one]) rest

theorem sorted_snoc (order : List Pair) (one : Pair) : ∀ seen, Sorted seen order →
    nameOf one ∉ seen ++ names order → (∀ i ∈ importsOf one, originOf i ∈ seen ++ names order) →
    Sorted seen (order ++ [one]) := by
  induction order with
  | nil =>
    intro seen _ new has
    simp only [names, List.map_nil, List.append_nil] at new has
    exact ⟨new, has, trivial⟩
  | cons first rest ih =>
    intro seen ⟨a, b, c⟩ new has
    refine ⟨a, b, ih _ c ?_ ?_⟩
    · simpa [names, List.append_assoc] using new
    · simpa [names, List.append_assoc] using has

/-- What is so of everything `load` has found: the order is right, and `done` says what is in it. -/
def Good (found : Found) : Prop :=
  Sorted [] found.«order» ∧ ∀ n, (found.«done».get n).isSome = true ↔ n ∈ names found.«order»

/-- What a run adds keeps that, loses nothing, and adds nothing that was being loaded. -/
def Adds (loading : List Text) (before after : Found) : Prop :=
  Good before → Good after ∧ (∀ n ∈ names before.«order», n ∈ names after.«order») ∧
    (∀ n ∈ names after.«order», n ∈ names before.«order» ∨ n ∉ loading)

def Yields {σ ε α : Type} (says : α → Prop) (x : E σ ε α) : Prop :=
  ∀ s r t, x s = some (.ok r, t) → says r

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

theorem pure_eq {σ ε α : Type} {a b : α} {s t : σ} (h : (pure a : E σ ε α) s = some (.ok b, t)) : a = b := by
  rw [pure_run] at h
  cases h
  rfl

theorem lift_eq {σ ε α : Type} {x : M α} {a : α} {s t : σ} (h : (liftM x : E σ ε α) s = some (.ok a, t)) :
    x = some (.ok a) := by
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r => cases r <;> cases h <;> rfl

theorem never {σ ε α : Type} {x : E σ ε Empty} {s t : σ} {a : α}
    (h : (Trellis.stopped x : E σ ε α) s = some (.ok a, t)) : False := by
  unfold Trellis.stopped at h
  obtain ⟨e, _, _, _⟩ := then_ok h
  exact e.elim

open Lean.Order in
theorem yields_admissible {σ ε α : Type} (says : α → Prop) :
    admissible (fun x : E σ ε α => Yields says x) := by
  refine admissible_pi_apply (fun (s : σ) (o : Option (Except (Why ε) α × σ)) =>
    ∀ r t, o = some (.ok r, t) → says r) (fun s => ?_)
  refine admissible_pi _ (fun r => admissible_pi _ (fun t => ?_))
  exact Option.admissible_eq_some (says r) (Except.ok r, t)

theorem loaded (found : Found) (name : Text) (b : Bool)
    (h : «load».«isLoaded» found name = some (.ok b)) : b = (found.«done».get name).isSome := by
  rw [«load».«isLoaded».eq_def] at h
  cases e : found.«done».get name <;> rw [e] at h <;> simp [pure_ok] at h <;> subst h <;> rfl

theorem Adds.refl (loading : List Text) (found : Found) : Adds loading found found :=
  fun good => ⟨good, fun _ h => h, fun _ h => .inl h⟩

theorem Adds.trans {loading : List Text} {a b c : Found} (first : Adds loading a b) (second : Adds loading b c) :
    Adds loading a c := by
  intro good
  obtain ⟨gb, kept, new⟩ := first good
  obtain ⟨gc, kept', new'⟩ := second gb
  refine ⟨gc, fun n h => kept' n (kept n h), fun n h => ?_⟩
  rcases new' n h with h | h
  · exact new n h
  · exact .inr h

section
open Lean.Order
set_option synthInstance.maxSize 2000
variable {A B C D F G σ ε R : Type}

theorem adm1 (says : A → R → Prop) :
    admissible (fun w : A → E σ ε R => ∀ a, Yields (says a) (w a)) :=
  admissible_pi_apply (fun a (f : E σ ε R) => Yields (says a) f) fun a => yields_admissible (says a)

theorem adm2 (says : A → B → R → Prop) :
    admissible (fun w : A → B → E σ ε R => ∀ a b, Yields (says a b) (w a b)) :=
  admissible_pi_apply (fun a (f : B → E σ ε R) => ∀ b, Yields (says a b) (f b)) fun a => adm1 (says a)

theorem adm3 (says : A → B → C → R → Prop) :
    admissible (fun w : A → B → C → E σ ε R => ∀ a b c, Yields (says a b c) (w a b c)) :=
  admissible_pi_apply (fun a (f : B → C → E σ ε R) => ∀ b c, Yields (says a b c) (f b c)) fun a => adm2 (says a)

theorem adm4 (says : A → B → C → D → R → Prop) :
    admissible (fun w : A → B → C → D → E σ ε R => ∀ a b c d, Yields (says a b c d) (w a b c d)) :=
  admissible_pi_apply (fun a (f : B → C → D → E σ ε R) => ∀ b c d, Yields (says a b c d) (f b c d))
    fun a => adm3 (says a)

theorem adm5 (says : A → B → C → D → F → R → Prop) :
    admissible (fun w : A → B → C → D → F → E σ ε R => ∀ a b c d f, Yields (says a b c d f) (w a b c d f)) :=
  admissible_pi_apply
    (fun a (g : B → C → D → F → E σ ε R) => ∀ b c d f, Yields (says a b c d f) (g b c d f))
    fun a => adm4 (says a)

theorem adm6 (says : A → B → C → D → F → G → R → Prop) :
    admissible (fun w : A → B → C → D → F → G → E σ ε R =>
      ∀ a b c d f g, Yields (says a b c d f g) (w a b c d f g)) :=
  admissible_pi_apply
    (fun a (w : B → C → D → F → G → E σ ε R) => ∀ b c d f g, Yields (says a b c d f g) (w b c d f g))
    fun a => adm5 (says a)

end

section
variable {σ ε : Type}

/-- What `enter` and `visitIn` give for a module that is new and not being loaded. -/
def Took (name : Text) (loading : List Text) (found result : Found) : Prop :=
  name ∉ loading → (Good found → name ∉ names found.«order») →
    Adds loading found result ∧ (Good found → name ∈ names result.«order»)

def Entered (w : Text → Text → «errors».«Result» «syntax».«Module» → List Text → Found → E σ ε Found) : Prop :=
  ∀ name source result loading found,
    Yields (Took name loading found) (w name source result loading found)

def Visited (w : List Import → Text → List Text → Found → E σ ε Found) : Prop :=
  ∀ imports source loading found,
    Yields (fun r => Adds loading found r ∧ (Good found → ∀ i ∈ imports, originOf i ∈ names r.«order»))
      (w imports source loading found)

def Saw (w : Text → Text → Int → List Text → Found → E σ ε Found) : Prop :=
  ∀ name path line loading found,
    Yields (fun r => Adds loading found r ∧ (Good found → name ∈ names r.«order»))
      (w name path line loading found)

def SawIn (w : List Text → Text → Text → Int → List Text → Found → E σ ε Found) : Prop :=
  ∀ places name path line loading found,
    Yields (Took name loading found) (w places name path line loading found)

theorem visiting (files : «standard/system».«Files».Ops σ ε) (abort : «world».«Abort».Ops σ ε)
    (folders : «record library others root» Text (List Text) Text) :
    Saw («load».«visit» files abort folders) := by
  refine («load».«enter».mutual_fixpoint_induct files abort folders Entered Visited Saw SawIn
    (adm5 _) (adm4 _) (adm5 _) (adm6 _) ?_ ?_ ?_ ?_).2.2.1
  · intro visitAll all name source result loading found s r t run new unseen
    dsimp only at run
    cases result with
    | «Err» problem =>
      cases problem
      exact (never run).elim
    | «Ok» tree =>
      obtain ⟨line, x1, written, x3, imports, x5, x6⟩ := tree
      dsimp only at run
      by_cases named : (written != name) = true
      · rw [if_pos named] at run
        obtain ⟨u, _, stops, _⟩ := then_ok run
        exact (never stops).elim
      · rw [if_neg named] at run
        have same : written = name := by simpa using named
        subst same
        obtain ⟨inside, u, ran, run⟩ := then_ok run
        obtain ⟨x, _, got, run⟩ := then_ok run
        cases pure_eq got
        cases pure_eq run
        have said := all _ _ _ _ _ _ _ ran
        refine ⟨fun good => ?_, fun good => by simp [names, nameOf]⟩
        obtain ⟨gi, kept, news⟩ := said.1 good
        have imported := said.2 good
        have absent : written ∉ names inside.«order» := by
          intro h
          rcases news _ h with h | h
          · exact unseen good h
          · exact h (by simp)
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · exact sorted_snoc _ _ [] gi.1 (by simpa [nameOf] using absent) (by simpa [importsOf] using imported)
        · intro n
          by_cases is : n = written
          · subst is
            simp [Map.get_set_self, names, nameOf]
          · simp only [Map.get_set_other _ _ _ _ is, names, List.map_append, List.map_cons, List.map_nil, nameOf,
              List.mem_append, List.mem_singleton]
            rw [gi.2 n]
            simp [names, is]
        · intro n h
          simp only [names, List.map_append, List.mem_append]
          exact .inl (kept n h)
        · intro n h
          simp only [names, List.map_append, List.map_cons, List.map_nil, nameOf, List.mem_append,
            List.mem_singleton] at h
          rcases h with h | h
          · rcases news n h with h | h
            · exact .inl h
            · exact .inr (fun m => h (List.mem_append_left _ m))
          · subst h
            exact .inr new
  · intro visitAll visit all saw imports source loading found s r t run
    dsimp only at run
    cases imports with
    | nil =>
      cases pure_eq run
      exact ⟨Adds.refl _ _, fun _ i h => absurd h (List.not_mem_nil)⟩
    | cons first rest =>
      obtain ⟨line, x1, origin, x3⟩ := first
      dsimp only at run
      obtain ⟨mid, u, one, more⟩ := then_ok run
      have a := saw _ _ _ _ _ _ _ _ one
      have b := all _ _ _ _ _ _ _ more
      refine ⟨a.1.trans b.1, fun good i h => ?_⟩
      obtain ⟨gm, _, _⟩ := a.1 good
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact (b.1 gm).2.1 _ (a.2 good)
      · exact b.2 gm i h
  · intro visitIn sawIn name path line loading found s r t run
    dsimp only at run
    by_cases cycle : loading.contains name = true
    · rw [if_pos cycle] at run
      obtain ⟨u, _, stops, _⟩ := then_ok run
      exact (never stops).elim
    · rw [if_neg cycle] at run
      have new : name ∉ loading := by simpa using cycle
      obtain ⟨is, u, known, run⟩ := then_ok run
      have known := loaded _ _ _ (lift_eq known)
      by_cases already : is = true
      · rw [if_pos already] at run
        cases pure_eq run
        refine ⟨Adds.refl _ _, fun good => (good.2 name).mp ?_⟩
        rw [← known, already]
      · rw [if_neg already] at run
        have unseen : Good found → name ∉ names found.«order» := by
          intro good h
          rw [← good.2 name, ← known] at h
          exact already h
        obtain ⟨std, _, _, run⟩ := then_ok run
        by_cases reserved : std = true
        · rw [if_pos reserved] at run
          obtain ⟨_, _, _, run⟩ := then_ok run
          exact sawIn _ _ _ _ _ _ _ _ _ run new unseen
        · rw [if_neg reserved] at run
          exact sawIn _ _ _ _ _ _ _ _ _ run new unseen
  · intro enter entered places name path line loading found s r t run new unseen
    dsimp only at run
    obtain ⟨held, _, _, run⟩ := then_ok run
    cases held with
    | nil => exact (never run).elim
    | cons first rest =>
      obtain ⟨source, contents⟩ := first
      cases rest with
      | nil =>
        obtain ⟨_, _, _, run⟩ := then_ok run
        obtain ⟨_, _, _, run⟩ := then_ok run
        exact entered _ _ _ _ _ _ _ _ run new unseen
      | cons second _ =>
        obtain ⟨other, _⟩ := second
        exact (never run).elim

end

/-! The claim. -/

theorem index_of {α : Type} (list : List α) (n : Nat) (v : α) (h : list[n]? = some v) :
    Trellis.index list (n : Int) = some (.ok v) := by
  unfold Trellis.index
  have : ¬ (n : Int) < 0 := by omega
  simp [this, h]
  rfl

theorem add_ok (a b c : Int) (h : Trellis.add a b = some (.ok c)) : c = a + b := by
  unfold Trellis.add Trellis.checked at h
  split at h
  · rw [pure_ok] at h; omega
  · exact absurd h nofun

theorem within_holds (seen : List Text) : ∀ (imports : List Import) (b : Bool),
    (∀ i ∈ imports, originOf i ∈ seen) → «claims».«within» imports seen = some (.ok b) → b = true := by
  intro imports
  induction imports with
  | nil =>
    intro b _ h
    rw [«claims».«within».eq_def] at h
    simp [pure_ok] at h
    exact h
  | cons first rest ih =>
    intro b all h
    rw [«claims».«within».eq_def] at h
    obtain ⟨x0, x1, origin, x3⟩ := first
    have here : origin ∈ seen := all _ (List.mem_cons_self ..)
    have : seen.contains origin = true := by simpa using here
    simp only [this, if_true, bind_pure, pure_bind] at h
    exact ih b (fun i hi => all i (List.mem_cons_of_mem _ hi)) h

theorem ordered_holds (order : List Pair) (n : Nat) (seen : List Text) (b : Bool)
    (right : Sorted seen (order.drop n))
    (h : «claims».«ordered» order n seen = some (.ok b)) : b = true := by
  induction k : order.length - n generalizing n seen with
  | zero =>
    rw [«claims».«ordered».eq_def] at h
    have high : (n : Int) ≥ Trellis.length order := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp [high, pure_ok] at h
    exact h
  | succ k more =>
    have small : n < order.length := by omega
    have there : order[n]? = some order[n] := List.getElem?_eq_getElem small
    rw [List.drop_eq_getElem_cons small] at right
    obtain ⟨new, imports, rest⟩ := right
    rw [«claims».«ordered».eq_def] at h
    have low : ¬ (n : Int) ≥ Trellis.length order := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    simp only [low, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure, index_of _ _ _ there,
      ok_bind] at h
    revert new imports rest h
    obtain ⟨⟨x0, x1, name, x3, has, x5, x6⟩, source⟩ := order[n]
    intro new imports rest h
    have new' : seen.contains name = false := by simpa [nameOf] using new
    simp only [new', Bool.not_false, if_true, bind_pure, pure_bind, bind_assoc] at h
    obtain ⟨inside, within, h⟩ := (bind_ok _ _ _).mp h
    have := within_holds seen has inside (by simpa [importsOf] using imports) within
    subst this
    simp only [if_true] at h
    obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
    subst this
    exact more (n + 1) _ rest h (by omega)

theorem good_start : Good («record done order».mk (Trellis.Map.empty : Trellis.Map Text Bool) []) :=
  ⟨trivial, fun n => by simp [names, Map.get_empty]⟩

theorem has_holds (wanted : Text) : ∀ (order : List Pair) (b : Bool), wanted ∈ names order →
    «claims».«has» order wanted = some (.ok b) → b = true := by
  intro order
  induction order with
  | nil => intro b here; exact absurd here (List.not_mem_nil)
  | cons first rest ih =>
    intro b here h
    rw [«claims».«has».eq_def] at h
    obtain ⟨⟨x0, x1, name, x3, x4, x5, x6⟩, source⟩ := first
    by_cases is : name = wanted
    · have : (name == wanted) = true := by simpa using is
      simp [this, pure_ok] at h
      exact h
    · have : (name == wanted) = false := by simpa using is
      simp only [this, Bool.false_eq_true, if_false, bind_pure, pure_bind] at h
      refine ih b ?_ h
      rcases List.mem_cons.mp here with e | e
      · exact absurd (by simpa [nameOf] using e.symm) is
      · exact e

theorem loading_right {σ ε : Type} (files : «standard/system».«Files».Ops σ ε) (abort : «world».«Abort».Ops σ ε)
    (library root : Text) :
    Yields (fun order => Sorted [] order ∧ text "main" ∈ names order) («load».«load» files abort library root) := by
  intro s order t run
  rw [«load».«load».eq_def] at run
  simp only [pure_bind, bind_pure] at run
  obtain ⟨others, _, _, run⟩ := then_ok run
  obtain ⟨main, _, _, run⟩ := then_ok run
  obtain ⟨found, _, first, run⟩ := then_ok run
  have said := visiting files abort _ _ _ _ _ _ _ _ _ first
  have good := (said.1 good_start).1
  have main := said.2 good_start
  obtain ⟨listed, _, _, run⟩ := then_ok run
  by_cases no : (!listed) = true
  · rw [if_pos no] at run
    cases pure_eq run
    exact ⟨good.1, main⟩
  · rw [if_neg no] at run
    obtain ⟨spread, _, _, run⟩ := then_ok run
    obtain ⟨all, _, second, run⟩ := then_ok run
    cases pure_eq run
    have more := (visiting files abort _ _ _ _ _ _ _ _ _ second).1 good
    exact ⟨more.1.1, more.2.1 _ main⟩

/-- A claim whose clauses never give `false` is only false where its body is. -/
theorem run_false {A : Type} (body : E (Unit × Unit) (Empty ⊕ A) Bool) (final : A → E (Unit × Unit) Empty Bool)
    (clauses : ∀ what s t, final what s ≠ some (.ok false, t))
    (h : Trellis.run (handling (σ := Unit) (ε := Empty) (L := Unit) (A := A) () body final) = some (.ok false)) :
    ∃ t, body ((), ()) = some (.ok false, t) := by
  unfold Trellis.run handling at h
  simp only [ExceptT.run, ExceptT.mk] at h
  cases e : body ((), ()) with
  | none => rw [e] at h; cases h
  | some q =>
    obtain ⟨r, t⟩ := q
    rw [e] at h
    cases r with
    | ok v =>
      cases h
      exact ⟨t, rfl⟩
    | error why =>
      cases why with
      | stop why => cases h
      | raised what =>
        cases what with
        | inl w => exact w.elim
        | inr w =>
          cases f : final w t with
          | none => simp [f] at h
          | some p =>
            obtain ⟨r, u⟩ := p
            simp only [Option.bind_some, f, Option.map_some] at h
            cases r with
            | ok v =>
              cases h
              exact absurd f (clauses _ _ _)
            | error why =>
              cases why with
              | stop why => cases h
              | raised what => exact nomatch what

theorem Proof.«claims».«loadOrdersModules».holds : Claim.«claims».«loadOrdersModules».holds := by
  intro files library root _ h
  rw [«claims».«loadOrdersModules».eq_def] at h
  obtain ⟨t, body⟩ := run_false _ _ (fun what s t h => by
    rcases what with ⟨path, line, message, _⟩ | what
    · cases h
    · exact nomatch what) h
  obtain ⟨order, _, loads, checks⟩ := then_ok body
  obtain ⟨right, main⟩ := loading_right _ _ _ _ _ _ _ loads
  obtain ⟨_, _, same, checks⟩ := then_ok checks
  cases pure_eq same
  obtain ⟨found, _, has, checks⟩ := then_ok checks
  have := has_holds _ _ _ main (lift_eq has)
  subst this
  simp only [if_true] at checks
  obtain ⟨sorted, _, ordered, checks⟩ := then_ok checks
  obtain ⟨_, _, same, checks⟩ := then_ok checks
  cases pure_eq same
  cases pure_eq checks
  exact Bool.noConfusion (ordered_holds order 0 [] false right (lift_eq ordered))
