import Model
set_option linter.unusedSimpArgs false
open Trellis

/-! What the functions on lists of names give. -/

theorem all_pure {α : Type} (p : α → Bool) (list : List α) :
    Trellis.all (m := Trellis.M) list (fun x => pure (p x)) = pure (list.all p) := by
  unfold Trellis.all
  induction list with
  | nil => rfl
  | cons x rest ih => rw [List.allM_cons, pure_bind, List.all_cons]; cases p x <;> simp [ih]

theorem filter_pure {α : Type} (p : α → Bool) (list : List α) :
    Trellis.filter (m := Trellis.M) list (fun x => pure (p x)) = pure (list.filter p) := by
  have aux : ∀ (rest done : List α), List.filterAuxM (m := Trellis.M) (fun x => pure (p x)) rest done =
      pure ((rest.filter p).reverse ++ done) := by
    intro rest
    induction rest with
    | nil => intro done; rfl
    | cons x more ih =>
      intro done
      rw [List.filterAuxM, pure_bind, ih, List.filter_cons]
      cases p x <;> simp
  unfold Trellis.filter List.filterM
  rw [aux, pure_bind, List.append_nil, List.reverse_reverse]

abbrev Entries := List (Text × Bool)

theorem place_mem (key : Trellis.Text) (value : Bool) (es : Entries) (x : Trellis.Text) :
    x ∈ (Trellis.Map.place key value es).map Prod.fst ↔ x = key ∨ x ∈ es.map Prod.fst := by
  induction es with
  | nil => simp [Trellis.Map.place]
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    unfold Trellis.Map.place
    by_cases same : key = k
    · subst same; simp
    by_cases before : key < k
    · simp [same, before]
    · rw [if_neg same, if_neg before, List.map_cons, List.mem_cons, ih, List.map_cons, List.mem_cons]
      exact or_left_comm

/-- What `sortedNames` gives. -/
def names (list : List Trellis.Text) (start : Trellis.Map Trellis.Text Bool) : Trellis.Map Trellis.Text Bool :=
  list.foldl (fun seen name => seen.set name true) start

theorem names_mem (list : List Trellis.Text) (start : Trellis.Map Trellis.Text Bool) (x : Trellis.Text) :
    x ∈ (names list start).keys ↔ x ∈ list ∨ x ∈ start.keys := by
  induction list generalizing start with
  | nil => simp [names]
  | cons n rest ih =>
    have := ih (start.set n true)
    unfold names at this ⊢
    rw [List.foldl_cons, this, List.mem_cons]
    have one : x ∈ (start.set n true).keys ↔ x = n ∨ x ∈ start.keys := place_mem n true start.entries x
    rw [one]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

abbrev sorted (list : List Trellis.Text) : List Trellis.Text := (names list Trellis.Map.empty).keys

theorem sorted_is (list : List Trellis.Text) : «util».«sortedNames» list = pure (sorted list) := by
  unfold «util».«sortedNames» Trellis.fold
  simp only [bind_pure_comp, List.foldlM_pure, map_pure]
  rfl

theorem sorted_mem (list : List Trellis.Text) (x : Trellis.Text) : x ∈ sorted list ↔ x ∈ list := by
  rw [names_mem]
  simp [Trellis.Map.keys, Trellis.Map.empty]


theorem union_is (a b : List Text) : «util».«union» a b = pure (sorted (a ++ b)) := by
  unfold «util».«union»
  simp only [sorted_is, bind_pure, pure_bind]

theorem without_is (a b : List Text) : «util».«without» a b = pure (a.filter (fun n => !b.contains n)) := by
  unfold «util».«without»
  simp only [filter_pure, bind_pure]

theorem within_is (a b : List Text) : «util».«within» a b = pure (a.all (fun n => b.contains n)) := by
  unfold «util».«within»
  simp only [all_pure, bind_pure]

/-! Steps of a run that gave a value. -/

section
variable {σ ε : Type}

theorem bind_gives {α β : Type} (x : E σ ε α) (f : α → E σ ε β) (s t : σ) (b : β) :
    (x >>= f) s = some (.ok b, t) ↔ ∃ a m, x s = some (.ok a, m) ∧ f a m = some (.ok b, t) := by
  rw [bind_run]
  cases h : x s with
  | none => simp
  | some r =>
    obtain ⟨r, m⟩ := r
    cases r with
    | error why => simp
    | ok a =>
      simp only [Option.bind_some]
      constructor
      · intro h; exact ⟨a, m, rfl, h⟩
      · rintro ⟨a', m', same, h⟩
        cases same
        exact h

theorem pure_gives {α : Type} (a b : α) (s t : σ) : (pure a : E σ ε α) s = some (.ok b, t) ↔ a = b ∧ s = t := by
  rw [pure_run]
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem lifted_gives {α : Type} (x : M α) (a : α) (s t : σ) :
    (liftM x : E σ ε α) s = some (.ok a, t) ↔ x = some (.ok a) ∧ s = t := by
  show Option.map (fun r => (r.mapError Why.stop, s)) x = some (.ok a, t) ↔ _
  cases x with
  | none => exact ⟨nofun, fun h => nomatch h.1⟩
  | some r =>
    cases r with
    | error why => exact ⟨nofun, fun h => nomatch h.1⟩
    | ok b => exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h, same⟩ => by cases h; cases same; rfl⟩

end

/-! ## The handler -/

abbrev Var := «record allowed bound» (List Text) (Option «shapes».«Type»)
abbrev Held := Unit × (Map Int Var × (Map Int (List Text) × (Int × (Int ×
  (Map Int (List «shapes».«EffectArgs») × Unit)))))

/-- The handler the claim gives `Types`, as `claims.trl` writes it. -/
def handler : «types».«Types».Ops Held (Empty ⊕ Empty) :=
  { «newVar» := (fun «allowed_» => do { let «id_» ← Pure.pure (← Trellis.read (fun l => l.2.2.1)); let v := (← Trellis.add (← Trellis.read (fun l => l.2.2.1)) (1 : Int)); Trellis.write (fun l => (l.1, (l.2.1, (v, l.2.2.2)))); let v := (Trellis.Map.set (← Trellis.read (fun l => l.1)) «id_» («record allowed bound».mk «allowed_» (Option.none : (Option «shapes».«Type»)))); Trellis.write (fun l => (v, l.2)); return «id_» }), «variables» := (fun _ => do { Pure.pure (← Trellis.read (fun l => l.2.2.1)) }), «variable» := (fun «id_» => do { Pure.pure (← «claims».«stored» (Trellis.Map.get (← Trellis.read (fun l => l.1)) «id_»)) }), «setVariable» := (fun «id_» «state_» => do { let v := (Trellis.Map.set (← Trellis.read (fun l => l.1)) «id_» «state_»); Trellis.write (fun l => (v, l.2)); return () }), «newMeta» := (fun _ => do { let «id_» ← Pure.pure (← Trellis.read (fun l => l.2.2.2.1)); let v := (← Trellis.add (← Trellis.read (fun l => l.2.2.2.1)) (1 : Int)); Trellis.write (fun l => (l.1, (l.2.1, (l.2.2.1, (v, l.2.2.2.2))))); return «id_» }), «meta» := (fun «id_» => do { Pure.pure (← «claims».«items» (Trellis.Map.get (← Trellis.read (fun l => l.2.1)) «id_»)) }), «setMeta» := (fun «id_» «found_» => do { let v := (Trellis.Map.set (← Trellis.read (fun l => l.2.1)) «id_» «found_»); Trellis.write (fun l => (l.1, (v, l.2.2))); return () }), «metaGiven» := (fun «id_» => do { Pure.pure (← «claims».«givenItems» (Trellis.Map.get (← Trellis.read (fun l => l.2.2.2.2.1)) «id_»)) }), «setMetaGiven» := (fun «id_» «found_» => do { let v := (Trellis.Map.set (← Trellis.read (fun l => l.2.2.2.2.1)) «id_» «found_»); Trellis.write (fun l => (l.1, (l.2.1, (l.2.2.1, (l.2.2.2.1, (v, l.2.2.2.2.2)))))); return () }) }

/-- What each effect unknown holds. -/
def held (s : Held) (id : Int) : List Text := (s.2.2.1.get id).getD []

theorem meta_gives (id : Int) (s t : Held) (a : List Text) (run : handler.«meta» id s = some (.ok a, t)) :
    a = held s id ∧ t = s := by
  obtain ⟨u, l⟩ := s
  simp only [handler, bind_pure, pure_bind, bind_run, read_run, Option.bind_some] at run
  unfold «claims».«items» at run
  unfold held
  cases found : l.2.1.get id <;> simp only [found, bind_pure] at run <;> cases run <;> exact ⟨rfl, rfl⟩

theorem setMeta_gives (id : Int) (x : List Text) (s t : Held) (a : Unit)
    (run : handler.«setMeta» id x s = some (.ok a, t)) : held t = fun w => if w = id then x else held s w := by
  obtain ⟨u, l⟩ := s
  simp only [handler, bind_pure, pure_bind, bind_run, read_run, write_run, pure_run, Option.bind_some,
    Option.some.injEq, Prod.mk.injEq] at run
  funext w
  rw [← run.2]
  by_cases same : w = id
  · subst same; simp [held, Map.get_set_self]
  · simp [held, same, Map.get_set_other _ _ _ _ same]

theorem metaGiven_holds (id : Int) (s t : Held) (a : List «shapes».«EffectArgs»)
    (run : handler.«metaGiven» id s = some (.ok a, t)) : held t = held s := by
  obtain ⟨u, l⟩ := s
  simp only [handler, bind_pure, pure_bind, bind_run, read_run, Option.bind_some] at run
  unfold «claims».«givenItems» at run
  cases found : l.2.2.2.2.1.get id <;> simp only [found, bind_pure] at run <;> cases run <;> rfl

theorem setMetaGiven_holds (id : Int) (x : List «shapes».«EffectArgs») (s t : Held) (a : Unit)
    (run : handler.«setMetaGiven» id x s = some (.ok a, t)) : held t = held s := by
  obtain ⟨u, l⟩ := s
  simp only [handler, bind_pure, pure_bind, bind_run, read_run, write_run, pure_run, Option.bind_some,
    Option.some.injEq, Prod.mk.injEq] at run
  rw [← run.2]
  rfl

/-- Keeping the types given to effects leaves what each unknown holds. -/
theorem keepGiven_holds (slot : Int) (taken : List Text) (brought : List «shapes».«EffectArgs») :
    ∀ s a m, «types».«keepGiven» handler slot taken brought s = some (.ok a, m) → held m = held s := by
  let Looks {α : Type} (x : E Held (Empty ⊕ Empty) α) : Prop := ∀ s a m, x s = some (.ok a, m) → held m = held s
  have done : ∀ {α : Type} (a : α), Looks (pure a) := by
    intro α a s b m run
    rw [pure_gives] at run
    rw [run.2]
  have bind : ∀ {α β : Type} {x : E Held (Empty ⊕ Empty) α} {f : α → E Held (Empty ⊕ Empty) β},
      Looks x → (∀ a, Looks (f a)) → Looks (x >>= f) := by
    intro α β x f first next s b m run
    rw [bind_gives] at run
    obtain ⟨a, n, one, two⟩ := run
    rw [next a _ _ _ two, first _ _ _ one]
  have lifted : ∀ {α : Type} (x : M α), Looks (liftM x) := by
    intro α x s a m run
    rw [lifted_gives] at run
    rw [run.2]
  have read : Looks (handler.«metaGiven» slot) := fun s a m run => metaGiven_holds _ _ _ _ run
  have wrote : ∀ given, Looks (handler.«setMetaGiven» slot given) :=
    fun given s a m run => setMetaGiven_holds _ _ _ _ _ run
  show Looks («types».«keepGiven» handler slot taken brought)
  induction brought with
  | nil =>
    unfold «types».«keepGiven»
    exact bind (done ()) (fun _ => done _)
  | cons one rest ih =>
    obtain ⟨id, args⟩ := one
    unfold «types».«keepGiven»
    simp only [bind_pure, pure_bind]
    repeat' (first
      | exact ih
      | exact read
      | exact wrote _
      | exact done _
      | exact lifted _
      | refine bind ?_ (fun _ => ?_)
      | split)

/-! ## All the effects of a set: those written, and those its unknowns hold -/

/-- Whether `x` is among the names written or those an unknown holds. -/
def Has (m : Int → List Text) (passed held' : List Text) (metas : List Int) (x : Text) : Prop :=
  x ∈ passed ∨ x ∈ held' ∨ ∃ id ∈ metas, x ∈ m id

theorem gathered (metas : List Int) : ∀ (start : List Text) (s : Held) (a : List Text) (t : Held),
    Trellis.fold (m := E Held (Empty ⊕ Empty)) metas start (fun found id => do
      pure (← liftM («util».«union» found (← handler.«meta» id)))) s = some (.ok a, t) →
    t = s ∧ ∀ x, x ∈ a ↔ x ∈ start ∨ ∃ id ∈ metas, x ∈ held s id := by
  induction metas with
  | nil =>
    intro start s a t run
    simp only [Trellis.fold, List.foldlM_nil, pure_gives] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨rfl, fun x => by simp⟩
  | cons first rest ih =>
    intro start s a t run
    simp only [Trellis.fold, List.foldlM_cons, bind_gives, lifted_gives] at run
    obtain ⟨next, n, ⟨found, n2, got, joined, rfl⟩, run⟩ := run
    obtain ⟨rfl, rfl⟩ := meta_gives _ _ _ _ got
    rw [union_is, pure_ok] at joined
    subst joined
    obtain ⟨same, members⟩ := ih _ _ _ _ run
    refine ⟨same, fun x => ?_⟩
    rw [members x, sorted_mem, List.mem_append]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem allEffects_gives (passed held' : List Text) (metas : List Int) (args : List «shapes».«EffectArgs»)
    (s : Held) (a : List Text) (t : Held)
    (run : «types».«allEffects» handler (.«Effects» passed held' metas args) s = some (.ok a, t)) :
    t = s ∧ ∀ x, x ∈ a ↔ Has (held s) passed held' metas x := by
  unfold «types».«allEffects» at run
  simp only [bind_pure, pure_bind, bind_gives, lifted_gives] at run
  obtain ⟨start, n, ⟨joined, rfl⟩, run⟩ := run
  rw [union_is, pure_ok] at joined
  subst joined
  obtain ⟨same, members⟩ := gathered metas _ _ _ _ run
  refine ⟨same, fun x => ?_⟩
  rw [members x, sorted_mem, List.mem_append]
  simp only [Has, or_assoc]

/-! ## The claim -/

theorem taken (source : «shapes».«Effects») (passed held' : List Text) (metas : List Int)
    (args : List «shapes».«EffectArgs») (s : Held) (a : Bool) (m : Held)
    (run : (do
      if (!(← «types».«absorb» handler source (.«Effects» passed held' metas args))) = true then pure true
      else do
        let taken ← «types».«allEffects» handler source
        let has ← «types».«allEffects» handler (.«Effects» passed held' metas args)
        liftM («util».«within» taken has) : E Held (Empty ⊕ Empty) Bool) s = some (.ok a, m)) : a = true := by
  rw [bind_gives] at run
  obtain ⟨absorbed, n, absorbing, run⟩ := run
  cases absorbed with
  | false =>
    simp only [Bool.not_false, ite_true, pure_gives] at run
    exact run.1.symm
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_gives, lifted_gives] at run
  obtain ⟨have_, m1, first, has, m2, second, last, _⟩ := run
  obtain ⟨sourcePassed, sourceHeld, sourceMetas, sourceArgs⟩ := source
  obtain ⟨same1, taken⟩ := allEffects_gives _ _ _ _ _ _ _ first
  subst same1
  obtain ⟨same2, targets⟩ := allEffects_gives _ _ _ _ _ _ _ second
  subst same2
  rw [within_is, pure_ok] at last
  rw [← last]
  -- what `absorb` did: found what of the source the target does not write, and put it in an unknown
  unfold «types».«absorb» at absorbing
  simp only [bind_pure, pure_bind, bind_gives, lifted_gives] at absorbing
  obtain ⟨brought, k0, _, into, k1, _, ok, k2, checked, absorbing⟩ := absorbing
  cases ok with
  | false => simp [pure_gives] at absorbing
  | true =>
  simp only [ite_true, bind_pure, pure_bind, bind_gives, lifted_gives] at absorbing
  obtain ⟨all, k3, listed, one, k4, ⟨left, rfl⟩, extra, k5, ⟨right, rfl⟩, absorbing⟩ := absorbing
  obtain ⟨same3, listed⟩ := allEffects_gives _ _ _ _ _ _ _ listed
  subst same3
  rw [without_is, pure_ok] at left right
  subst left right
  -- every effect of the source, as it now is, is one the target has
  apply List.all_eq_true.2
  intro x member
  rw [List.contains_iff_mem, targets]
  rw [taken] at member
  unfold «types».«absorbInto» at absorbing
  have extras : ∀ x, Has (held k3) sourcePassed sourceHeld sourceMetas x → x ∉ passed → x ∉ held' →
      x ∈ List.filter (fun n => !held'.contains n) (List.filter (fun n => !passed.contains n) all) := by
    intro x has notPassed notHeld
    simp only [List.mem_filter, listed]
    exact ⟨⟨has, by simp [notPassed]⟩, by simp [notHeld]⟩
  split at absorbing
  · rename_i none
    simp only [bind_pure, pure_gives] at absorbing
    obtain ⟨_, rfl⟩ := absorbing
    have empty : List.filter (fun n => !held'.contains n) (List.filter (fun n => !passed.contains n) all) = [] := by
      apply List.length_eq_zero_iff.1
      have := beq_iff_eq.1 none
      simp only [Trellis.length, Int.ofNat_eq_natCast] at this
      omega
    by_cases inPassed : x ∈ passed
    · exact .inl inPassed
    by_cases inHeld : x ∈ held'
    · exact .inr (.inl inHeld)
    have := extras x member inPassed inHeld
    rw [empty] at this
    cases this
  · simp only [bind_pure, pure_bind] at absorbing
    split at absorbing
    · simp [pure_gives] at absorbing
    · simp only [bind_pure, pure_bind, bind_gives, lifted_gives] at absorbing
      obtain ⟨i, j1, ⟨hi, rfl⟩, j, j2, ⟨hj, rfl⟩, before, j3, got, joined, j4, ⟨hjoined, rfl⟩, _, j5, wrote, i', j6, ⟨_, rfl⟩, _, j7, kept, done⟩ := absorbing
      obtain ⟨rfl, rfl⟩ := meta_gives _ _ _ _ got
      rw [pure_gives] at done
      obtain ⟨_, rfl⟩ := done
      rw [keepGiven_holds _ _ _ _ _ _ kept] at member ⊢
      have now := setMeta_gives _ _ _ _ _ wrote
      rw [union_is, pure_ok] at hjoined
      subst hjoined
      -- both look up the first unknown
      have found : ∀ v, Trellis.index metas (0 : Int) = some (.ok v) → v ∈ metas ∧ metas.head? = some v := by
        intro v h
        unfold Trellis.index at h
        cases metas with
        | nil => simp at h; cases h
        | cons first rest => simp [pure_ok] at h; subst h; exact ⟨List.mem_cons_self, rfl⟩
      have first_i := found i hi
      have first_j := found j hj
      have same : i = j := Option.some.inj (first_i.2.symm.trans first_j.2)
      subst same
      have grows : ∀ id y, y ∈ held j3 id → y ∈ held j5 id := by
        intro id y h
        rw [now]
        by_cases e : id = i
        · subst e; simp only [ite_true, sorted_mem, List.mem_append]; exact .inl h
        · simp only [e, ite_false]; exact h
      have added : ∀ y, y ∈ List.filter (fun n => !held'.contains n) (List.filter (fun n => !passed.contains n) all) →
          y ∈ held j5 i := by
        intro y h
        rw [now]; simp only [ite_true, sorted_mem, List.mem_append]; exact .inr h
      by_cases inPassed : x ∈ passed
      · exact .inl inPassed
      by_cases inHeld : x ∈ held'
      · exact .inr (.inl inHeld)
      refine .inr (.inr ?_)
      -- it was there before, or it is what was just put in
      have old : Has (held j3) sourcePassed sourceHeld sourceMetas x →
          ∃ id ∈ metas, x ∈ held j5 id := fun has => ⟨i, first_i.1, added x (extras x has inPassed inHeld)⟩
      rcases member with p | h | ⟨id, sourceHas, there⟩
      · exact old (.inl p)
      · exact old (.inr (.inl h))
      · rw [now] at there
        by_cases e : id = i
        · simp only [e, ite_true, sorted_mem, List.mem_append] at there
          rcases there with was | new
          · exact ⟨i, first_i.1, grows i x was⟩
          · exact ⟨i, first_i.1, added x new⟩
        · simp only [e, ite_false] at there
          exact old (.inr (.inr ⟨id, sourceHas, there⟩))

theorem Proof.«claims».«absorbedEffectsAreTaken».holds : Claim.«claims».«absorbedEffectsAreTaken».holds := by
  intro variables unknowns source target _ _ run
  obtain ⟨passed, held', metas, args⟩ := target
  change Trellis.run (handling (variables, unknowns, (0 : Int), (0 : Int), Map.empty, ())
    (do
      if (!(← «types».«absorb» handler source (.«Effects» passed held' metas args))) = true then pure true
      else do
        let taken ← «types».«allEffects» handler source
        let has ← «types».«allEffects» handler (.«Effects» passed held' metas args)
        liftM («util».«within» taken has)) (fun x => nomatch x)) =
    some (.ok false) at run
  unfold Trellis.run handling at run
  simp only [ExceptT.run, ExceptT.mk] at run
  cases ran : (do
      if (!(← «types».«absorb» handler source (.«Effects» passed held' metas args))) = true then pure true
      else do
        let taken ← «types».«allEffects» handler source
        let has ← «types».«allEffects» handler (.«Effects» passed held' metas args)
        liftM («util».«within» taken has) : E Held (Empty ⊕ Empty) Bool) ((), variables, unknowns, 0, 0, Map.empty, ()) with
  | none => rw [ran] at run; simp at run
  | some r =>
    obtain ⟨r, m⟩ := r
    rw [ran] at run
    cases r with
    | ok v =>
      have := taken _ _ _ _ _ _ _ _ ran
      subst this
      cases run
    | error why =>
      cases why with
      | stop w => cases run
      | raised w =>
        cases w with
        | inl e => cases e
        | inr e => cases e
