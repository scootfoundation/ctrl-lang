import Model
set_option linter.unusedSimpArgs false
open Trellis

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

abbrev Ty := «shapes».«Type»
abbrev Arg := «shapes».«Argument»
abbrev Fld := «shapes».«Field»
abbrev Var := «record allowed bound» (List Text) (Option Ty)

/-! ## What it is for two types to be alike

Under what the variables are bound to, `B`: the same, or the same once a bound variable is followed,
or built the same way of parts that are alike. -/

inductive Item where
  | ty (t : Ty)
  | tys (l : List Ty)
  | arg (a : Arg)
  | args (l : List Arg)
  | fields (l : List Fld)

inductive Alike (B : Int → Option Ty) : Item → Item → Prop where
  | refl (i) : Alike B i i
  | left {v x t} : B v = some x → Alike B (.ty x) (.ty t) → Alike B (.ty (.«TVar» v)) (.ty t)
  | right {v x t} : B v = some x → Alike B (.ty t) (.ty x) → Alike B (.ty t) (.ty (.«TVar» v))
  | con {n a b} : Alike B (.args a) (.args b) → Alike B (.ty (.«TCon» n a)) (.ty (.«TCon» n b))
  | fn {p q r s e f} : Alike B (.tys p) (.tys q) → Alike B (.ty r) (.ty s) →
      Alike B (.ty (.«TFun» p r e)) (.ty (.«TFun» q s f))
  | record {a b} : Alike B (.fields a) (.fields b) → Alike B (.ty (.«TRecord» a)) (.ty (.«TRecord» b))
  | effects (a b) : Alike B (.arg (.«ArgumentEffects» a)) (.arg (.«ArgumentEffects» b))
  | type {x y} : Alike B (.ty x) (.ty y) → Alike B (.arg (.«ArgumentType» x)) (.arg (.«ArgumentType» y))
  | tysCons {x y xs ys} : Alike B (.ty x) (.ty y) → Alike B (.tys xs) (.tys ys) →
      Alike B (.tys (x :: xs)) (.tys (y :: ys))
  | argsCons {x y xs ys} : Alike B (.arg x) (.arg y) → Alike B (.args xs) (.args ys) →
      Alike B (.args (x :: xs)) (.args (y :: ys))
  | fieldsCons {n x y xs ys} : Alike B (.ty x) (.ty y) → Alike B (.fields xs) (.fields ys) →
      Alike B (.fields (.«Field» n x :: xs)) (.fields (.«Field» n y :: ys))

theorem Alike.symm {B i j} (h : Alike B i j) : Alike B j i := by
  induction h with
  | refl i => exact .refl i
  | left bound _ ih => exact .right bound ih
  | right bound _ ih => exact .left bound ih
  | con _ ih => exact .con ih
  | fn _ _ a b => exact .fn a b
  | record _ ih => exact .record ih
  | effects a b => exact .effects b a
  | type _ ih => exact .type ih
  | tysCons _ _ a b => exact .tysCons a b
  | argsCons _ _ a b => exact .argsCons a b
  | fieldsCons _ _ a b => exact .fieldsCons a b

/-- `B'` binds what `B` does, and may bind more. -/
def Extends (B B' : Int → Option Ty) : Prop := ∀ v x, B v = some x → B' v = some x

theorem Extends.refl (B) : Extends B B := fun _ _ h => h
theorem Extends.trans {A B C} (a : Extends A B) (b : Extends B C) : Extends A C := fun v x h => b v x (a v x h)

theorem Alike.mono {B B' i j} (more : Extends B B') (h : Alike B i j) : Alike B' i j := by
  induction h with
  | refl i => exact .refl i
  | left bound _ ih => exact .left (more _ _ bound) ih
  | right bound _ ih => exact .right (more _ _ bound) ih
  | con _ ih => exact .con ih
  | fn _ _ a b => exact .fn a b
  | record _ ih => exact .record ih
  | effects a b => exact .effects a b
  | type _ ih => exact .type ih
  | tysCons _ _ a b => exact .tysCons a b
  | argsCons _ _ a b => exact .argsCons a b
  | fieldsCons _ _ a b => exact .fieldsCons a b

/-- What `prune` comes to: `t` with its bound variables followed. -/
inductive Chain (B : Int → Option Ty) : Ty → Ty → Prop where
  | other {t} : (∀ v, t ≠ .«TVar» v) → Chain B t t
  | unbound {v} : B v = none → Chain B (.«TVar» v) (.«TVar» v)
  | bound {v x t} : B v = some x → Chain B x t → Chain B (.«TVar» v) t

/-- A type that is not a bound variable. -/
def Root (B : Int → Option Ty) (t : Ty) : Prop := ∀ v, t = .«TVar» v → B v = none

theorem Chain.root {B t u} (h : Chain B t u) : Root B u := by
  induction h with
  | other no => exact fun v same => absurd same (no v)
  | unbound none => intro v same; cases same; exact none
  | bound _ _ ih => exact ih

theorem Chain.same {B t u w} (a : Chain B t u) (b : Chain B t w) : u = w := by
  induction a with
  | other no =>
    cases b with
    | other => rfl
    | unbound => rfl
    | bound => exact absurd rfl (no _)
  | unbound none =>
    cases b with
    | other => rfl
    | unbound => rfl
    | bound some => rw [none] at some; cases some
  | bound some _ ih =>
    cases b with
    | other no => exact absurd rfl (no _)
    | unbound none => rw [none] at some; cases some
    | bound some' later => rw [some] at some'; cases some'; exact ih later

theorem Alike.underLeft {B B' a a' u} (more : Extends B B') (chain : Chain B a a')
    (h : Alike B' (.ty a') (.ty u)) : Alike B' (.ty a) (.ty u) := by
  induction chain with
  | other => exact h
  | unbound => exact h
  | bound some _ ih => exact .left (more _ _ some) (ih h)

theorem Alike.underRight {B B' a a' u} (more : Extends B B') (chain : Chain B a a')
    (h : Alike B' (.ty u) (.ty a')) : Alike B' (.ty u) (.ty a) := by
  induction chain with
  | other => exact h
  | unbound => exact h
  | bound some _ ih => exact .right (more _ _ some) (ih h)

theorem Alike.through {B B' a a' b b'} (more : Extends B B') (first : Chain B a a') (second : Chain B b b')
    (h : Alike B' (.ty a') (.ty b')) : Alike B' (.ty a) (.ty b) :=
  .underLeft more first (.underRight more second h)

/-! ## What the store does

`look s` is what each variable holds in the state `s`, as the handler of `Types` keeps it. -/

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

open Lean.Order in
/-- What a claim says of the runs that give a value may be said of a recursive function. -/
theorem adm {α : Type} (Q : σ → α → σ → Prop) :
    admissible (fun x : E σ ε α => ∀ s a m, x s = some (.ok a, m) → Q s a m) :=
  admissible_pi_apply (fun s (r : Option (Except (Why ε) α × σ)) => ∀ a m, r = some (.ok a, m) → Q s a m)
    (fun s => admissible_pi _ (fun a => admissible_pi _ (fun m => Option.admissible_eq_some (Q s a m) (Except.ok a, m))))

structure Store (h : «types».«Types».Ops σ ε) (look : σ → Int → Var) : Prop where
  variable' : ∀ v s, h.«variable» v s = some (.ok (look s v), s)
  set : ∀ v x s a t, h.«setVariable» v x s = some (.ok a, t) →
    look t = fun w => if w = v then x else look s w
  meta' : ∀ v s a t, h.«meta» v s = some (.ok a, t) → t = s
  setMeta : ∀ v x s a t, h.«setMeta» v x s = some (.ok a, t) → look t = look s
  metaGiven : ∀ v s a t, h.«metaGiven» v s = some (.ok a, t) → t = s
  setMetaGiven : ∀ v x s a t, h.«setMetaGiven» v x s = some (.ok a, t) → look t = look s

def binds (look : σ → Int → Var) (s : σ) (v : Int) : Option Ty := (look s v).«bound»

variable {h : «types».«Types».Ops σ ε} {look : σ → Int → Var} (store : Store h look)
include store

local notation "B" => binds look

theorem prune_gives : ∀ t s u m, «types».«prune» h t s = some (.ok u, m) → m = s ∧ Chain (B s) t u := by
  refine «types».«prune».fixpoint_induct h
    (motive_1 := fun followed => ∀ kind bound s u m, followed kind bound s = some (.ok u, m) →
      m = s ∧ ((bound = none ∧ u = kind) ∨ ∃ next, bound = some next ∧ Chain (B s) next u))
    (motive_2 := fun prune => ∀ t s u m, prune t s = some (.ok u, m) → m = s ∧ Chain (B s) t u)
    ?adm1 ?adm2 ?followed ?prune
  case adm1 =>
    exact Lean.Order.admissible_pi_apply _ (fun kind => Lean.Order.admissible_pi_apply _ (fun bound => adm _))
  case adm2 =>
    exact Lean.Order.admissible_pi_apply _ (fun t => adm _)
  case followed =>
    intro prune ih kind bound s u m run
    cases bound with
    | none =>
      simp only [bind_pure, pure_bind, pure_gives] at run
      exact ⟨run.2.symm, Or.inl ⟨rfl, run.1.symm⟩⟩
    | some next =>
      simp only [bind_pure] at run
      have := ih next s u m run
      exact ⟨this.1, Or.inr ⟨next, rfl, this.2⟩⟩
  case prune =>
    intro followed ih t s u m run
    cases t with
    | «TVar» v =>
      simp only [bind_pure, pure_bind, bind_gives, store.variable'] at run
      obtain ⟨x, n, got, run⟩ := run
      simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at got
      obtain ⟨rfl, rfl⟩ := got
      obtain ⟨same, which⟩ := ih _ _ _ _ _ run
      refine ⟨same, ?_⟩
      rcases which with ⟨none, rfl⟩ | ⟨next, some, chain⟩
      · exact .unbound none
      · exact .bound some chain
    | _ =>
      simp only [bind_pure, pure_gives] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨rfl, .other (fun v => by simp)⟩

/-! `occurs` only looks. -/

def Keeps {α : Type} (x : E σ ε α) : Prop := ∀ s a m, x s = some (.ok a, m) → m = s

omit store in
theorem Keeps.pure {α : Type} (a : α) : Keeps (pure a : E σ ε α) := by
  intro s b m run; rw [pure_gives] at run; exact run.2.symm

omit store in
theorem Keeps.bind {α β : Type} {x : E σ ε α} {f : α → E σ ε β} (first : Keeps x) (later : ∀ a, Keeps (f a)) :
    Keeps (x >>= f) := by
  intro s b m run
  rw [bind_gives] at run
  obtain ⟨a, n, one, two⟩ := run
  rw [later a _ _ _ two, first _ _ _ one]

omit store in
theorem Keeps.lifted {α : Type} (x : M α) : Keeps (liftM x : E σ ε α) := by
  intro s a m run; rw [lifted_gives] at run; exact run.2.symm

omit store in
theorem Keeps.ite {α : Type} {c : Prop} [Decidable c] {x y : E σ ε α} (a : Keeps x) (b : Keeps y) :
    Keeps (if c then x else y) := by split <;> assumption

theorem Keeps.prune (t : Ty) : Keeps («types».«prune» h t) :=
  fun s u m run => (prune_gives store t s u m run).1

theorem givenIn_keeps (e : «shapes».«Effects») : Keeps («types».«givenIn» h e) := by
  have each : ∀ (metas : List Int) (start : List «shapes».«EffectArgs»),
      Keeps (Trellis.fold (m := E σ ε) metas start (fun found id => do pure (found ++ (← h.«metaGiven» id)))) := by
    intro metas
    induction metas with
    | nil =>
      intro start s a m run
      simp only [Trellis.fold, List.foldlM_nil, pure_gives] at run
      exact run.2.symm
    | cons first rest ih =>
      intro start s a m run
      simp only [Trellis.fold, List.foldlM_cons, bind_gives] at run
      obtain ⟨next, n, ⟨found, n2, got, joined⟩, run⟩ := run
      rw [pure_gives] at joined
      obtain ⟨_, rfl⟩ := joined
      have one := store.metaGiven _ _ _ _ got
      subst one
      exact ih _ _ _ _ run
  intro s a m run
  obtain ⟨passed, held, metas, args⟩ := e
  unfold «types».«givenIn» at run
  simp only [bind_pure, pure_bind] at run
  exact each _ _ _ _ _ run

set_option maxHeartbeats 2000000 in
theorem occurs_keeps (id : Int) : ∀ t, Keeps («types».«occurs» h id t) := by
  have adm1 : ∀ α : Type, Lean.Order.admissible (fun f : α → E σ ε Bool => ∀ a, Keeps (f a)) :=
    fun α => Lean.Order.admissible_pi_apply _ (fun _ => adm _)
  refine «types».«occurs».fixpoint_induct h id
    (motive_1 := fun f => ∀ a, Keeps (f a)) (motive_2 := fun f => ∀ a, Keeps (f a))
    (motive_3 := fun f => ∀ a, Keeps (f a)) (motive_4 := fun f => ∀ a, Keeps (f a))
    (motive_5 := fun f => ∀ a, Keeps (f a)) (motive_6 := fun f => ∀ a, Keeps (f a))
    (adm1 _) (adm1 _) (adm1 _) (adm1 _) (adm1 _) (adm1 _) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros
  all_goals with_reducible repeat' (first
    | intro _
    | dsimp only
    | apply Keeps.bind
    | apply Keeps.ite
    | exact Keeps.pure _
    | exact Keeps.prune store _
    | exact Keeps.lifted _
    | exact givenIn_keeps store _
    | solve_by_elim (maxDepth := 2)
    | split)
/-! ## `unify` -/

/-- What a run that says `true` comes to. -/
def Says (P : σ → σ → Prop) (x : E σ ε Bool) : Prop := ∀ s a m, x s = some (.ok a, m) → a = true → P s m

local notation "Grows" s:max m:max => Extends (B s) (B m)

theorem allEffects_keeps (e) : ∀ s a m, «types».«allEffects» h e s = some (.ok a, m) → Grows s m := by
  intro s a m run
  obtain ⟨passed, held, metas, args⟩ := e
  unfold «types».«allEffects» at run
  simp only [bind_pure, pure_bind, bind_gives, lifted_gives] at run
  obtain ⟨first, n, ⟨_, rfl⟩, run⟩ := run
  have all : ∀ (l : List Int) start s a m,
      Trellis.fold (m := E σ ε) l start (fun found id => do
        pure (← liftM («util».«union» found (← h.«meta» id)))) s = some (.ok a, m) → look m = look s := by
    intro l
    induction l with
    | nil =>
      intro start s a m run
      simp only [Trellis.fold, List.foldlM_nil, pure_gives] at run
      rw [run.2]
    | cons x rest ih =>
      intro start s a m run
      simp only [Trellis.fold, List.foldlM_cons, bind_gives, lifted_gives] at run
      obtain ⟨next, n, ⟨found, n2, got, _, rfl⟩, run⟩ := run
      rw [ih _ _ _ _ run, store.meta' _ _ _ _ got]
  have := all _ _ _ _ _ run
  intro v x bound
  simpa [binds, this] using bound

theorem unifyVars_says (first second : Int) : ∀ s a m, B s first = none → B s second = none →
    «types».«unifyVars» h first second s = some (.ok a, m) → a = true →
    Grows s m ∧ Alike (B m) (.ty (.«TVar» first)) (.ty (.«TVar» second)) := by
  intro s a m unbound1 unbound2 run done
  subst done
  unfold «types».«unifyVars» at run
  by_cases same : first = second
  · subst same
    simp only [beq_self_eq_true, ite_true, pure_gives] at run
    rw [run.2]
    exact ⟨Extends.refl _, .refl _⟩
  · have differ : (first == second) = false := by simpa using same
    simp only [differ, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_gives, store.variable'] at run
    obtain ⟨a, m1, got1, b, m2, got2, run⟩ := run
    cases got1; cases got2
    -- binding the first to the second, from a state that binds what `s` does
    have last : ∀ n t, B n = B s →
        h.«setVariable» first ⟨(look s first).«allowed», some (.«TVar» second)⟩ n = some (.ok (), t) →
        Grows s t ∧ Alike (B t) (.ty (.«TVar» first)) (.ty (.«TVar» second)) := by
      intro n t kept wrote
      have now := store.set _ _ _ _ _ wrote
      have bound : B t first = some (.«TVar» second) := by simp [binds, now]
      refine ⟨fun v x was => ?_, .left bound (.refl _)⟩
      have : v ≠ first := by
        intro e; subst e; rw [unbound1] at was; cases was
      have : B t v = B n v := by simp [binds, now, this]
      rw [this, kept]; exact was
    split at run
    · simp only [bind_pure, pure_bind, bind_gives, lifted_gives] at run
      obtain ⟨shared, m3, ⟨_, rfl⟩, run⟩ := run
      split at run
      · simp [pure_gives] at run
      · simp only [bind_pure, pure_bind, bind_gives] at run
        obtain ⟨_, m4, wrote, _, m5, wrote', run⟩ := run
        rw [pure_gives] at run
        obtain ⟨_, rfl⟩ := run
        refine last m4 _ ?_ wrote'
        have now := store.set _ _ _ _ _ wrote
        funext v
        by_cases e : v = second <;> simp [binds, now, e]
    · simp only [bind_pure, pure_bind, bind_gives] at run
      obtain ⟨_, m3, wrote, run⟩ := run
      rw [pure_gives] at run
      obtain ⟨_, rfl⟩ := run
      exact last s _ rfl wrote

theorem unifyVar_says (id : Int) (other : Ty) : ∀ s a m, B s id = none → Root (B s) other →
    «types».«unifyVar» h id other s = some (.ok a, m) → a = true →
    Grows s m ∧ Alike (B m) (.ty (.«TVar» id)) (.ty other) := by
  intro s a m unbound root run done
  have bind : ∀ name, «types».«bindVar» h id other name s = some (.ok a, m) →
      Grows s m ∧ Alike (B m) (.ty (.«TVar» id)) (.ty other) := by
    intro name run
    subst done
    unfold «types».«bindVar» at run
    simp only [bind_pure, pure_bind, bind_gives, store.variable'] at run
    obtain ⟨state, m1, got, run⟩ := run
    cases got
    have check : ∃ refused m2, m2 = s ∧ (if refused = true then (pure false : E σ ε Bool)
        else do
          if (← «types».«occurs» h id other) = true then pure false
          else do
            h.«setVariable» id ⟨(look s id).«allowed», some other⟩
            pure true) m2 = some (.ok true, m) := by
      split at run
      all_goals (try simp only [bind_pure, pure_bind] at run)
      · exact ⟨_, s, rfl, run⟩
      · exact ⟨false, s, rfl, run⟩
    obtain ⟨refused, m2, rfl, run⟩ := check
    cases refused with
    | true => simp [pure_gives] at run
    | false =>
      simp only [Bool.false_eq_true, ite_false, bind_gives] at run
      obtain ⟨found, m3, looked, run⟩ := run
      have := occurs_keeps store id other _ _ _ looked
      subst this
      cases found with
      | true => simp [pure_gives] at run
      | false =>
        simp only [Bool.false_eq_true, ite_false, bind_gives, pure_gives] at run
        obtain ⟨_, m4, wrote, _, rfl⟩ := run
        have now := store.set _ _ _ _ _ wrote
        have bound : B m4 id = some other := by simp [binds, now]
        refine ⟨fun v x was => ?_, .left bound (.refl _)⟩
        have : v ≠ id := by
          intro e; subst e; rw [unbound] at was; cases was
        have keep : B m4 v = B m3 v := by simp [binds, now, this]
        rw [keep]; exact was
  unfold «types».«unifyVar» at run
  cases other with
  | «TVar» w =>
    simp only [bind_pure] at run
    exact unifyVars_says store id w s a m unbound (root w rfl) run done
  | _ =>
    simp only [bind_pure] at run
    exact bind _ run
omit store in
theorem length_cons_eq {α β : Type} {x : α} {y : β} {xs ys} (h : (x :: xs).length = (y :: ys).length) :
    xs.length = ys.length := by simpa using h

theorem keepGiven_looks (slot : Int) (taken : List Text) (brought : List «shapes».«EffectArgs») :
    ∀ s a m, «types».«keepGiven» h slot taken brought s = some (.ok a, m) → look m = look s := by
  -- reading, giving back and `setMetaGiven` leave the variables, and so does any mix of them
  let Looks {α : Type} (x : E σ ε α) : Prop := ∀ s a m, x s = some (.ok a, m) → look m = look s
  have done : ∀ {α : Type} (a : α), Looks (pure a) := by
    intro α a s b m run
    rw [pure_gives] at run
    rw [run.2]
  have bind : ∀ {α β : Type} {x : E σ ε α} {f : α → E σ ε β}, Looks x → (∀ a, Looks (f a)) → Looks (x >>= f) := by
    intro α β x f first next s b m run
    rw [bind_gives] at run
    obtain ⟨a, n, one, two⟩ := run
    rw [next a _ _ _ two, first _ _ _ one]
  have lifted : ∀ {α : Type} (x : M α), Looks (liftM x) := by
    intro α x s a m run
    rw [lifted_gives] at run
    rw [run.2]
  have read : Looks (h.«metaGiven» slot) := by
    intro s a m run
    rw [store.metaGiven _ _ _ _ run]
  have wrote : ∀ given, Looks (h.«setMetaGiven» slot given) :=
    fun given s a m run => store.setMetaGiven _ _ _ _ _ run
  show Looks («types».«keepGiven» h slot taken brought)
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

set_option maxHeartbeats 2000000 in
/-- A run of `unify` that says `true` only adds bindings, and leaves the two types alike. -/
theorem unify_says : ∀ a b, Says (fun s m => Grows s m ∧ Alike (B m) (.ty a) (.ty b)) («types».«unify» h a b) := by
  have adm2 : ∀ (α β : Type) (P : α → β → σ → σ → Prop),
      Lean.Order.admissible (fun f : α → β → E σ ε Bool => ∀ a b, Says (P a b) (f a b)) :=
    fun α β P => Lean.Order.admissible_pi_apply _ (fun a => Lean.Order.admissible_pi_apply _ (fun b =>
      adm (fun s r m => r = true → P a b s m)))
  have adm4 : ∀ (α β γ δ : Type) (P : α → β → γ → δ → σ → σ → Prop),
      Lean.Order.admissible (fun f : α → β → γ → δ → E σ ε Bool => ∀ a b c d, Says (P a b c d) (f a b c d)) :=
    fun α β γ δ P => Lean.Order.admissible_pi_apply _ (fun a => Lean.Order.admissible_pi_apply _ (fun b =>
      Lean.Order.admissible_pi_apply _ (fun c => Lean.Order.admissible_pi_apply _ (fun d =>
        adm (fun s r m => r = true → P a b c d s m)))))
  have adm3 : ∀ (α β γ : Type) (P : α → β → γ → σ → σ → Prop),
      Lean.Order.admissible (fun f : α → β → γ → E σ ε Bool => ∀ a b c, Says (P a b c) (f a b c)) :=
    fun α β γ P => Lean.Order.admissible_pi_apply _ (fun a => Lean.Order.admissible_pi_apply _ (fun b =>
      Lean.Order.admissible_pi_apply _ (fun c => adm (fun s r m => r = true → P a b c s m))))
  refine «types».«unify».fixpoint_induct h
    (motive_1 := fun f => ∀ x y, Says (fun s m => Grows s m) (f x y))
    (motive_2 := fun f => ∀ x y, Says (fun s m => Grows s m) (f x y))
    (motive_3 := fun f => ∀ x y, Says (fun s m => Grows s m) (f x y))
    (motive_4 := fun f => ∀ x y, Says (fun s m => Grows s m ∧
      (x.length = y.length → Alike (B m) (.tys x) (.tys y))) (f x y))
    (motive_5 := fun f => ∀ x y, Says (fun s m => Grows s m ∧ Alike (B m) (.ty x) (.ty y)) (f x y))
    (motive_6 := fun f => ∀ x y, Says (fun s m => Root (B s) x → Root (B s) y →
      Grows s m ∧ Alike (B m) (.ty x) (.ty y)) (f x y))
    (motive_7 := fun f => ∀ x y, Says (fun s m => Grows s m ∧ Alike (B m) (.ty x) (.ty (.«TRecord» y))) (f x y))
    (motive_8 := fun f => ∀ x y, Says (fun s m => Grows s m ∧
      (x.length = y.length → Alike (B m) (.fields x) (.fields y))) (f x y))
    (motive_9 := fun f => ∀ x p r e, Says (fun s m => Grows s m ∧ Alike (B m) (.ty x) (.ty (.«TFun» p r e))) (f x p r e))
    (motive_10 := fun f => ∀ x n y, Says (fun s m => Grows s m ∧ Alike (B m) (.ty x) (.ty (.«TCon» n y))) (f x n y))
    (motive_11 := fun f => ∀ x y, Says (fun s m => Grows s m ∧
      (x.length = y.length → Alike (B m) (.args x) (.args y))) (f x y))
    (motive_12 := fun f => ∀ x y, Says (fun s m => Grows s m ∧ Alike (B m) (.arg x) (.arg y)) (f x y))
    (adm2 _ _ _) (adm2 _ _ _) (adm2 _ _ _) (adm2 _ _ _) (adm2 _ _ _) (adm2 _ _ _) (adm2 _ _ _) (adm2 _ _ _)
    (adm4 _ _ _ _ _) (adm3 _ _ _ _) (adm2 _ _ _) (adm2 _ _ _)
    ?absorb ?sameArgs ?sameAsGiven ?unifyAll ?unify ?unifyOther ?unifyRecord ?unifyFields ?unifyFun ?unifyCon
    ?unifyArguments ?unifyArgument
  case absorb =>
    intro sameArgs ih source target s a m run done
    subst done
    obtain ⟨passed, held, metas, args⟩ := target
    simp only [bind_pure, pure_bind, bind_gives, lifted_gives] at run
    obtain ⟨brought, n1, read, into, n1', read', same, n2, checked, run⟩ := run
    have a1 := givenIn_keeps store _ _ _ _ read
    subst a1
    have a2 := givenIn_keeps store _ _ _ _ read'
    subst a2
    cases same with
    | false => simp [pure_gives] at run
    | true =>
      have first := ih _ _ _ _ _ checked rfl
      simp only [ite_true, bind_pure, pure_bind, bind_gives, lifted_gives] at run
      obtain ⟨all, n3, listed, one, n4, ⟨_, rfl⟩, extra, n5, ⟨_, rfl⟩, run⟩ := run
      have second := allEffects_keeps store _ _ _ _ listed
      have third : B m = B n3 := by
        unfold «types».«absorbInto» at run
        split at run
        · simp only [bind_pure, pure_gives] at run; rw [run.2]
        · simp only [bind_pure, pure_bind] at run
          split at run
          · simp [pure_gives] at run
          · simp only [bind_pure, pure_bind, bind_gives, lifted_gives] at run
            obtain ⟨i, k1, ⟨_, rfl⟩, j, k2, ⟨_, rfl⟩, held', k3, got, joined, k4, ⟨_, rfl⟩, _, k5, wrote,
              m', k6, ⟨_, rfl⟩, _, k7, kept, run⟩ := run
            rw [pure_gives] at run
            obtain ⟨_, rfl⟩ := run
            have c := keepGiven_looks store _ _ _ _ _ _ kept
            have a := store.setMeta _ _ _ _ _ wrote
            have b := store.meta' _ _ _ _ got
            funext v; simp [binds, a, b, c]
      exact Extends.trans first (Extends.trans second (third ▸ Extends.refl _))
  case sameArgs =>
    intro sameArgs sameAsGiven ih1 ih2 first second s a m run done
    subst done
    cases first with
    | nil => simp only [bind_pure, pure_gives] at run; rw [run.2]; exact Extends.refl _
    | cons one rest =>
      obtain ⟨id, args⟩ := one
      simp only [bind_pure, pure_bind, bind_gives, lifted_gives] at run
      obtain ⟨found, n1, ⟨_, rfl⟩, same, n2, checked, run⟩ := run
      cases same with
      | false => simp [pure_gives] at run
      | true =>
        simp only [ite_true, bind_pure] at run
        exact Extends.trans (ih2 _ _ _ _ _ checked rfl) (ih1 _ _ _ _ _ run rfl)
  case sameAsGiven =>
    intro unifyAll ih args other s a m run done
    subst done
    cases other with
    | none => simp only [bind_pure, pure_gives] at run; rw [run.2]; exact Extends.refl _
    | some found =>
      simp only [bind_pure] at run
      exact (ih _ _ _ _ _ run rfl).1
  case unifyAll =>
    intro unifyAll unify ih1 ih2 first second s a m run done
    subst done
    cases first with
    | nil =>
      simp only [bind_pure, pure_gives] at run
      rw [run.2]
      refine ⟨Extends.refl _, fun same => ?_⟩
      cases second with
      | nil => exact .refl _
      | cons _ _ => simp at same
    | cons x xs =>
      cases second with
      | nil =>
        simp only [bind_pure, pure_gives] at run
        rw [run.2]
        exact ⟨Extends.refl _, fun same => by simp at same⟩
      | cons y ys =>
        simp only [bind_pure, pure_bind, bind_gives] at run
        obtain ⟨ok, n, checked, run⟩ := run
        cases ok with
        | false => simp [pure_gives] at run
        | true =>
          simp only [ite_true, bind_pure] at run
          have one := ih2 _ _ _ _ _ checked rfl
          have rest := ih1 _ _ _ _ _ run rfl
          exact ⟨one.1.trans rest.1, fun same =>
            .tysCons (one.2.mono rest.1) (rest.2 (length_cons_eq same))⟩
  case unify =>
    intro unifyOther ih first second s a m run done
    subst done
    simp only [bind_pure, pure_bind, bind_gives] at run
    obtain ⟨a', n1, one, b', n2, two, run⟩ := run
    obtain ⟨rfl, first'⟩ := prune_gives store _ _ _ _ one
    obtain ⟨rfl, second'⟩ := prune_gives store _ _ _ _ two
    have finish : Grows n2 m ∧ Alike (B m) (.ty a') (.ty b') → Grows n2 m ∧ Alike (B m) (.ty first) (.ty second) :=
      fun ⟨more, alike⟩ => ⟨more, .through more first' second' alike⟩
    apply finish
    cases a' with
    | «TVar» id =>
      simp only [bind_pure] at run
      exact unifyVar_says store id b' _ _ _ (first'.root id rfl) second'.root run rfl
    | _ =>
      simp only [bind_pure] at run
      exact ih _ _ _ _ _ run rfl first'.root second'.root
  case unifyOther =>
    intro unifyRecord unifyFun unifyCon ih1 ih2 ih3 x y s a m run done rootX rootY
    subst done
    cases y with
    | «TVar» id =>
      simp only [bind_pure] at run
      have := unifyVar_says store id x _ _ _ (rootY id rfl) rootX run rfl
      refine ⟨this.1, ?_⟩
      -- the two the other way round
      have back : ∀ i j, Alike (B m) i j → Alike (B m) j i := fun i j h => Alike.symm h
      exact back _ _ this.2
    | «TCon» name args =>
      simp only [bind_pure] at run
      exact ih3 _ _ _ _ _ _ run rfl
    | «TRigid» name =>
      simp only [bind_pure, lifted_gives] at run
      obtain ⟨same, rfl⟩ := run
      refine ⟨Extends.refl _, ?_⟩
      unfold «types».«isRigid» at same
      cases x with
      | «TRigid» other =>
        simp only [bind_pure, pure_ok, beq_iff_eq] at same
        rw [same]
        exact .refl _
      | _ => simp [pure_ok] at same
    | «TFun» params result effects =>
      simp only [bind_pure] at run
      exact ih2 _ _ _ _ _ _ _ run rfl
    | «TRecord» fields =>
      simp only [bind_pure] at run
      exact ih1 _ _ _ _ _ run rfl
  case unifyRecord =>
    intro unifyFields ih x fields s a m run done
    subst done
    cases x with
    | «TRecord» mine =>
      simp only [bind_pure, pure_bind] at run
      split at run
      · rename_i long
        try simp only [bind_pure] at run
        have := ih _ _ _ _ _ run rfl
        have same : mine.length = fields.length := by
          have : (mine.length : Int) = fields.length := by simpa [Trellis.length] using long
          omega
        exact ⟨this.1, .record (this.2 same)⟩
      · simp [pure_gives] at run
    | _ => simp [pure_gives] at run
  case unifyFields =>
    intro unify unifyFields ih1 ih2 first second s a m run done
    subst done
    cases first with
    | nil =>
      simp only [bind_pure, pure_gives] at run
      rw [run.2]
      refine ⟨Extends.refl _, fun same => ?_⟩
      cases second with
      | nil => exact .refl _
      | cons _ _ => simp at same
    | cons x xs =>
      obtain ⟨name, x⟩ := x
      cases second with
      | nil =>
        simp only [bind_pure, pure_gives] at run
        rw [run.2]
        exact ⟨Extends.refl _, fun same => by simp at same⟩
      | cons y ys =>
        obtain ⟨other, y⟩ := y
        cases names : name == other with
        | false => simp [names, pure_gives] at run
        | true =>
          simp only [names, ite_true, bind_pure, pure_bind, bind_gives] at run
          obtain ⟨ok, n, checked, run⟩ := run
          cases ok with
          | false => simp [pure_gives] at run
          | true =>
            simp only [ite_true, bind_pure] at run
            have one := ih1 _ _ _ _ _ checked rfl
            have rest := ih2 _ _ _ _ _ run rfl
            have : name = other := by simpa using names
            subst this
            exact ⟨one.1.trans rest.1, fun same =>
              .fieldsCons (one.2.mono rest.1) (rest.2 (length_cons_eq same))⟩
  case unifyFun =>
    intro absorb unifyAll unify ih1 ih2 ih3 x params result effects s a m run done
    subst done
    cases x with
    | «TFun» mine myResult myEffects =>
      simp only [bind_pure, pure_bind, Bool.false_eq_true, ite_false] at run
      split at run
      next long =>
        simp only [bind_gives, lifted_gives] at run
        obtain ⟨passed, n1, ⟨_, rfl⟩, run⟩ := run
        cases passed with
        | false => simp [pure_gives] at run
        | true =>
          simp only [ite_true, bind_gives] at run
          obtain ⟨all, n2, checked, run⟩ := run
          cases all with
          | false => simp [pure_gives] at run
          | true =>
            simp only [ite_true, bind_gives] at run
            obtain ⟨one, n3, checked', run⟩ := run
            cases one with
            | false => simp [pure_gives] at run
            | true =>
              simp only [ite_true, bind_gives] at run
              obtain ⟨there, n4, taken, run⟩ := run
              cases there with
              | false => simp [pure_gives] at run
              | true =>
                simp only [ite_true] at run
                have same : mine.length = params.length := by
                  have : (mine.length : Int) = params.length := by simpa [Trellis.length] using long
                  omega
                have first := ih2 _ _ _ _ _ checked rfl
                have second := ih3 _ _ _ _ _ checked' rfl
                have third := ih1 _ _ _ _ _ taken rfl
                have fourth := ih1 _ _ _ _ _ run rfl
                have later := third.trans fourth
                exact ⟨first.1.trans (second.1.trans later),
                  .fn ((first.2 same).mono (second.1.trans later)) (second.2.mono later)⟩
      next => simp [pure_gives] at run
    | _ => simp [pure_gives] at run
  case unifyCon =>
    intro unifyArguments ih x name args s a m run done
    subst done
    cases x with
    | «TCon» mine myArgs =>
      cases names : mine == name with
      | false => simp [names, pure_gives] at run
      | true =>
        simp only [names, ite_true, bind_pure, pure_bind] at run
        split at run
        · rename_i long
          try simp only [bind_pure] at run
          have both := ih _ _ _ _ _ run rfl
          have same : myArgs.length = args.length := by
            have : (myArgs.length : Int) = args.length := by simpa [Trellis.length] using long
            omega
          have : mine = name := by simpa using names
          subst this
          exact ⟨both.1, .con (both.2 same)⟩
        · simp [pure_gives] at run
    | _ => simp [pure_gives] at run
  case unifyArguments =>
    intro unifyArguments unifyArgument ih1 ih2 first second s a m run done
    subst done
    cases first with
    | nil =>
      simp only [bind_pure, pure_gives] at run
      rw [run.2]
      refine ⟨Extends.refl _, fun same => ?_⟩
      cases second with
      | nil => exact .refl _
      | cons _ _ => simp at same
    | cons x xs =>
      cases second with
      | nil =>
        simp only [bind_pure, pure_gives] at run
        rw [run.2]
        exact ⟨Extends.refl _, fun same => by simp at same⟩
      | cons y ys =>
        simp only [bind_pure, pure_bind, bind_gives] at run
        obtain ⟨ok, n, checked, run⟩ := run
        cases ok with
        | false => simp [pure_gives] at run
        | true =>
          simp only [ite_true, bind_pure] at run
          have one := ih2 _ _ _ _ _ checked rfl
          have rest := ih1 _ _ _ _ _ run rfl
          exact ⟨one.1.trans rest.1, fun same =>
            .argsCons (one.2.mono rest.1) (rest.2 (length_cons_eq same))⟩
  case unifyArgument =>
    intro absorb unify ih1 ih2 x y s a m run done
    subst done
    cases x with
    | «ArgumentEffects» e =>
      cases y with
      | «ArgumentEffects» f =>
        simp only [bind_pure, pure_bind, bind_gives] at run
        obtain ⟨ok, n, checked, run⟩ := run
        cases ok with
        | false => simp [pure_gives] at run
        | true =>
          simp only [ite_true, bind_pure] at run
          exact ⟨(ih1 _ _ _ _ _ checked rfl).trans (ih1 _ _ _ _ _ run rfl), .effects _ _⟩
      | «ArgumentType» _ => simp [pure_gives] at run
    | «ArgumentType» t =>
      cases y with
      | «ArgumentType» u =>
        simp only [bind_pure] at run
        have := ih2 _ _ _ _ _ run rfl
        exact ⟨this.1, .type this.2⟩
      | «ArgumentEffects» _ => simp [pure_gives] at run

end

/-! ## A variable limited to some types stays so -/

section
variable {σ ε : Type} {h : «types».«Types».Ops σ ε} {look : σ → Int → Var} (store : Store h look)

local notation "B" => binds look

/-- The type a variable comes to is one of `A`, or a variable limited to some of them. -/
def Fine (look : σ → Int → Var) (A : List Text) (s : σ) (t : Ty) : Prop :=
  (∃ w, t = .«TVar» w ∧ (look s w).«allowed» ≠ [] ∧ ∀ n ∈ (look s w).«allowed», n ∈ A) ∨
    (∃ n a, t = .«TCon» n a ∧ n ∈ A)

def Inside (look : σ → Int → Var) (A : List Text) (x : Int) (s : σ) : Prop :=
  ∃ t, Chain (binds look s) (.«TVar» x) t ∧ Fine look A s t

/-- A run leaves the variable inside its limits if it was. -/
def Holds {α : Type} (look : σ → Int → Var) (A : List Text) (x : Int) (run : E σ ε α) : Prop :=
  ∀ s a m, run s = some (.ok a, m) → Inside look A x s → Inside look A x m

variable {A : List Text} {x : Int}

theorem Inside.same {s m : σ} (kept : look m = look s) (inside : Inside look A x s) : Inside look A x m := by
  have binding : binds look m = binds look s := by funext v; simp [binds, kept]
  obtain ⟨t, chain, fine⟩ := inside
  refine ⟨t, by rw [binding]; exact chain, ?_⟩
  unfold Fine at fine ⊢
  rw [kept]
  exact fine

theorem Holds.keeps {α : Type} {r : E σ ε α} (same : ∀ s a m, r s = some (.ok a, m) → look m = look s) :
    Holds look A x r := fun s a m run inside => inside.same (same s a m run)

theorem Holds.pure {α : Type} (a : α) : Holds look A x (pure a : E σ ε α) :=
  .keeps (fun s b m run => by rw [pure_gives] at run; rw [run.2])

theorem Holds.lifted {α : Type} (v : M α) : Holds look A x (liftM v : E σ ε α) :=
  .keeps (fun s b m run => by rw [lifted_gives] at run; rw [run.2])

theorem Holds.bind {α β : Type} {r : E σ ε α} {f : α → E σ ε β} (first : Holds look A x r)
    (later : ∀ a, Holds look A x (f a)) : Holds look A x (r >>= f) := by
  intro s b m run inside
  rw [bind_gives] at run
  obtain ⟨a, n, one, two⟩ := run
  exact later a _ _ _ two (first _ _ _ one inside)

theorem Holds.ite {α : Type} {c : Prop} [Decidable c] {y z : E σ ε α} (a : Holds look A x y)
    (b : Holds look A x z) : Holds look A x (if c then y else z) := by split <;> assumption

/-- A chain goes on as it did when more is bound. -/
theorem Chain.extend {C C' : Int → Option Ty} (more : Extends C C') {t u : Ty} (chain : Chain C t u) :
    ∀ u', Chain C' u u' → Chain C' t u' := by
  induction chain with
  | other => exact fun _ h => h
  | unbound => exact fun _ h => h
  | bound some _ ih => exact fun u' h => .bound (more _ _ some) (ih u' h)

/-- Binding an unbound variable `v` to `other`, where what `v` came to still ends in limits. -/
theorem Inside.after {s m : σ} {v : Int} {other : Ty} (unbound : B s v = none)
    (bound : B m v = some other) (rest : ∀ w, w ≠ v → B m w = B s w)
    (ends : ∀ t, Fine look A s t → t ≠ .«TVar» v → Fine look A m t)
    (here : Fine look A s (.«TVar» v) → ∃ u, Chain (B m) other u ∧ Fine look A m u)
    (inside : Inside look A x s) : Inside look A x m := by
  obtain ⟨t, chain, fine⟩ := inside
  have more : Extends (B s) (B m) := by
    intro w y was
    have : w ≠ v := fun e => by rw [e, unbound] at was; cases was
    rw [rest w this]; exact was
  by_cases at_v : t = .«TVar» v
  · subst at_v
    obtain ⟨u, on, good⟩ := here fine
    exact ⟨u, chain.extend more u (.bound bound on), good⟩
  · refine ⟨t, chain.extend more t ?_, ends t fine at_v⟩
    have root := chain.root
    cases t with
    | «TVar» w =>
      have : w ≠ v := fun e => at_v (by rw [e])
      exact .unbound (by rw [rest w this]; exact root w rfl)
    | _ => exact .other (fun w => by simp)

include store

theorem unifyVars_holds (first second : Int) : ∀ s a m, B s first = none → B s second = none →
    «types».«unifyVars» h first second s = some (.ok a, m) → Inside look A x s → Inside look A x m := by
  intro s a m unbound1 unbound2 run inside
  unfold «types».«unifyVars» at run
  by_cases same : first = second
  · subst same
    simp only [beq_self_eq_true, ite_true, pure_gives] at run
    rw [← run.2]; exact inside
  · have differ : (first == second) = false := by simpa using same
    simp only [differ, Bool.false_eq_true, ite_false, bind_pure, pure_bind, bind_gives, store.variable'] at run
    obtain ⟨one, m1, got1, two, m2, got2, run⟩ := run
    cases got1; cases got2
    -- the first bound to the second, which is left limited to `limit`
    have last : ∀ t (limit : List Text),
        (∀ w, look t w = if w = first then ⟨(look s first).«allowed», some (.«TVar» second)⟩
          else if w = second then ⟨limit, (look s second).«bound»⟩ else look s w) →
        ((look s first).«allowed» ≠ [] → limit ≠ [] ∧ ∀ n ∈ limit, n ∈ (look s first).«allowed») →
        ((look s second).«allowed» ≠ [] → ((∀ n ∈ (look s second).«allowed», n ∈ A) →
          limit ≠ [] ∧ ∀ n ∈ limit, n ∈ A)) → Inside look A x t := by
      intro t limit now from_first from_second
      have other_ne : second ≠ first := fun e => same e.symm
      have at_second : look t second = ⟨limit, (look s second).«bound»⟩ := by
        rw [now]; simp [other_ne]
      refine Inside.after (v := first) (other := .«TVar» second) unbound1 ?_ ?_ ?_ ?_ inside
      · simp [binds, now]
      · intro w ne
        simp only [binds, now, ne, ite_false]
        split
        · rename_i e; rw [e]
        · rfl
      · intro u fine not_first
        rcases fine with ⟨w, rfl, ne, sub⟩ | con
        · have w_ne : w ≠ first := fun e => not_first (by rw [e])
          refine Or.inl ⟨w, rfl, ?_⟩
          by_cases e : w = second
          · subst e
            rw [at_second]
            exact from_second ne sub
          · simp only [now, w_ne, e, ite_false]; exact ⟨ne, sub⟩
        · exact Or.inr con
      · intro fine
        rcases fine with ⟨w, is, ne, sub⟩ | ⟨n, a, is, _⟩
        · cases is
          refine ⟨.«TVar» second, .unbound ?_, Or.inl ⟨second, rfl, ?_⟩⟩
          · simp only [binds, at_second]; exact unbound2
          · rw [at_second]
            have := from_first ne
            exact ⟨this.1, fun n member => sub n (this.2 n member)⟩
        · cases is
    split at run
    · simp only [bind_pure, pure_bind, bind_gives, lifted_gives] at run
      obtain ⟨shared, m3, ⟨both, rfl⟩, run⟩ := run
      split at run
      · simp only [pure_gives] at run; rw [← run.2]; exact inside
      · rename_i some_shared
        simp only [bind_pure, pure_bind, bind_gives] at run
        obtain ⟨_, m4, wrote, _, m5, wrote', run⟩ := run
        rw [pure_gives] at run
        obtain ⟨_, rfl⟩ := run
        have now1 := store.set _ _ _ _ _ wrote
        have now2 := store.set _ _ _ _ _ wrote'
        have nonempty : shared ≠ [] := fun e => by
          subst e; exact some_shared (by simp [Trellis.length])
        have members : ∀ n ∈ shared, n ∈ (look s first).«allowed» ∧
            ((look s second).«allowed» ≠ [] → n ∈ (look s second).«allowed») := by
          unfold «types».«allowedBoth» at both
          split at both
          · rename_i none
            simp only [bind_pure, pure_ok] at both
            subst both
            have : (look s second).«allowed» = [] := by
              apply List.length_eq_zero_iff.1
              have := beq_iff_eq.1 none
              simp only [Trellis.length, Int.ofNat_eq_natCast] at this
              omega
            exact fun n member => ⟨member, fun ne => absurd this ne⟩
          · simp only [bind_pure] at both
            unfold «util».«both» at both
            simp only [filter_pure, bind_pure, pure_ok] at both
            subst both
            intro n member
            simp only [List.mem_filter, List.contains_iff_mem] at member
            exact ⟨member.1, fun _ => member.2⟩
        refine last m5 shared (fun w => ?_) (fun _ => ⟨nonempty, fun n m => (members n m).1⟩)
          (fun ne sub => ⟨nonempty, fun n m => sub n ((members n m).2 ne)⟩)
        rw [now2]
        simp only [now1]
    · rename_i unlimited
      simp only [bind_pure, pure_bind, bind_gives] at run
      obtain ⟨_, m3, wrote, run⟩ := run
      rw [pure_gives] at run
      obtain ⟨_, rfl⟩ := run
      have now := store.set _ _ _ _ _ wrote
      have empty : (look s first).«allowed» = [] := by
        cases allowed : (look s first).«allowed» with
        | nil => rfl
        | cons n rest =>
          refine absurd ?_ unlimited
          rw [allowed]
          apply decide_eq_true
          simp only [Trellis.length, Int.ofNat_eq_natCast, List.length_cons]; omega
      refine last m3 (look s second).«allowed» (fun w => ?_) (fun ne => absurd empty ne)
        (fun ne sub => ⟨ne, sub⟩)
      rw [now]
      by_cases e1 : w = first
      · simp only [e1, ite_true]
      · by_cases e2 : w = second
        · subst e2; simp only [e1, ite_false, ite_true]
        · simp only [e1, e2, ite_false]

theorem unifyVar_holds (no_blank : text "" ∉ A) (id : Int) (other : Ty) : ∀ s a m, B s id = none →
    Root (B s) other → «types».«unifyVar» h id other s = some (.ok a, m) → Inside look A x s → Inside look A x m := by
  intro s a m unbound root run inside
  -- a type that is not a variable, whose name the check of the limits is given
  have bind : ∀ name, (∀ n a, other = .«TCon» n a → name = n) → ((∀ n a, other ≠ .«TCon» n a) → name = text "") →
      (∀ w, other ≠ .«TVar» w) → «types».«bindVar» h id other name s = some (.ok a, m) → Inside look A x m := by
    intro name of_con of_else not_var run
    unfold «types».«bindVar» at run
    simp only [bind_pure, pure_bind, bind_gives, store.variable'] at run
    obtain ⟨state, m1, got, run⟩ := run
    cases got
    have check : ∃ refused : Bool, (refused = false → (look s id).«allowed» ≠ [] → name ∈ (look s id).«allowed») ∧
        (if refused = true then (pure false : E σ ε Bool)
        else do
          if (← «types».«occurs» h id other) = true then pure false
          else do
            h.«setVariable» id ⟨(look s id).«allowed», some other⟩
            pure true) s = some (.ok a, m) := by
      split at run
      all_goals (try simp only [bind_pure, pure_bind] at run)
      · refine ⟨_, fun allowed _ => ?_, run⟩
        simpa using allowed
      · rename_i unlimited
        refine ⟨false, fun _ ne => absurd ?_ unlimited, run⟩
        apply decide_eq_true
        cases allowed : (look s id).«allowed» with
        | nil => exact absurd allowed ne
        | cons _ _ => simp only [Trellis.length, Int.ofNat_eq_natCast, List.length_cons]; omega
    obtain ⟨refused, allows, run⟩ := check
    cases refused with
    | true =>
      simp only [ite_true, pure_gives] at run
      rw [← run.2]; exact inside
    | false =>
      simp only [Bool.false_eq_true, ite_false, bind_gives] at run
      obtain ⟨found, m3, looked, run⟩ := run
      have := occurs_keeps store id other _ _ _ looked
      subst this
      cases found with
      | true =>
        simp only [ite_true, pure_gives] at run
        rw [← run.2]; exact inside
      | false =>
        simp only [Bool.false_eq_true, ite_false, bind_gives, pure_gives] at run
        obtain ⟨_, m4, wrote, _, rfl⟩ := run
        have now := store.set _ _ _ _ _ wrote
        refine Inside.after (v := id) (other := other) unbound ?_ ?_ ?_ ?_ inside
        · simp [binds, now]
        · intro w ne; simp [binds, now, ne]
        · intro u fine not_id
          rcases fine with ⟨w, rfl, ne, sub⟩ | con
          · have w_ne : w ≠ id := fun e => not_id (by rw [e])
            refine Or.inl ⟨w, rfl, ?_⟩
            simp only [now, w_ne, ite_false]; exact ⟨ne, sub⟩
          · exact Or.inr con
        · intro fine
          rcases fine with ⟨w, is, ne, sub⟩ | ⟨n, a, is, _⟩
          · cases is
            have named : name ∈ A := sub _ (allows rfl ne)
            refine ⟨other, .other not_var, Or.inr ?_⟩
            by_cases con : ∃ n a, other = .«TCon» n a
            · obtain ⟨n, a, is⟩ := con
              exact ⟨n, a, is, of_con n a is ▸ named⟩
            · have := of_else (fun n a e => con ⟨n, a, e⟩)
              exact absurd (this ▸ named) no_blank
          · cases is
  unfold «types».«unifyVar» at run
  cases other with
  | «TVar» w =>
    simp only [bind_pure] at run
    exact unifyVars_holds store id w s a m unbound (root w rfl) run inside
  | «TCon» n args =>
    simp only [bind_pure] at run
    exact bind n (fun n' a' e => by cases e; rfl) (fun no => absurd rfl (no _ _)) (fun w => by simp) run
  | _ =>
    simp only [bind_pure] at run
    exact bind (text "") (fun n' a' e => by cases e) (fun _ => rfl) (fun w => by simp) run

theorem allEffects_holds (e) : Holds look A x («types».«allEffects» h e) := by
  intro s a m run inside
  refine inside.same ?_
  obtain ⟨passed, held, metas, args⟩ := e
  unfold «types».«allEffects» at run
  simp only [bind_pure, pure_bind, bind_gives, lifted_gives] at run
  obtain ⟨first, n, ⟨_, rfl⟩, run⟩ := run
  have all : ∀ (l : List Int) start s a m,
      Trellis.fold (m := E σ ε) l start (fun found id => do
        pure (← liftM («util».«union» found (← h.«meta» id)))) s = some (.ok a, m) → look m = look s := by
    intro l
    induction l with
    | nil =>
      intro start s a m run
      simp only [Trellis.fold, List.foldlM_nil, pure_gives] at run
      rw [run.2]
    | cons y rest ih =>
      intro start s a m run
      simp only [Trellis.fold, List.foldlM_cons, bind_gives, lifted_gives] at run
      obtain ⟨next, n, ⟨found, n2, got, _, rfl⟩, run⟩ := run
      rw [ih _ _ _ _ run, store.meta' _ _ _ _ got]
  exact all _ _ _ _ _ run

theorem givenIn_holds (e : «shapes».«Effects») : Holds look A x («types».«givenIn» h e) := by
  refine Holds.keeps (fun s a m run => ?_)
  have same := givenIn_keeps store e s a m run
  rw [same]

theorem absorbInto_holds (extra : List Text) (metas : List Int) (brought : List «shapes».«EffectArgs») :
    Holds look A x («types».«absorbInto» h extra metas brought) := by
  unfold «types».«absorbInto»
  refine Holds.keeps (fun s a m run => ?_)
  split at run
  · simp only [bind_pure, pure_gives] at run; rw [run.2]
  · simp only [bind_pure, pure_bind] at run
    split at run
    · simp only [pure_gives] at run; rw [run.2]
    · simp only [bind_pure, pure_bind, bind_gives, lifted_gives] at run
      obtain ⟨i, k1, ⟨_, rfl⟩, j, k2, ⟨_, rfl⟩, held', k3, got, joined, k4, ⟨_, rfl⟩, _, k5, wrote,
        m', k6, ⟨_, rfl⟩, _, k7, kept, run⟩ := run
      rw [pure_gives] at run
      obtain ⟨_, rfl⟩ := run
      rw [keepGiven_looks store _ _ _ _ _ _ kept, store.setMeta _ _ _ _ _ wrote, store.meta' _ _ _ _ got]

set_option maxHeartbeats 4000000 in
/-- No step of `unify` takes a limited variable outside its limits. -/
theorem unify_holds (no_blank : text "" ∉ A) : ∀ a b, Holds look A x («types».«unify» h a b) := by
  have adm1 : ∀ (α β : Type), Lean.Order.admissible (fun f : α → β → E σ ε Bool => ∀ a b, Holds look A x (f a b)) :=
    fun α β => Lean.Order.admissible_pi_apply _ (fun a => Lean.Order.admissible_pi_apply _ (fun b =>
      adm (fun s _ m => Inside look A x s → Inside look A x m)))
  have adm3 : ∀ (α β γ : Type), Lean.Order.admissible
      (fun f : α → β → γ → E σ ε Bool => ∀ a b c, Holds look A x (f a b c)) :=
    fun α β γ => Lean.Order.admissible_pi_apply _ (fun a => Lean.Order.admissible_pi_apply _ (fun b =>
      Lean.Order.admissible_pi_apply _ (fun c => adm (fun s _ m => Inside look A x s → Inside look A x m))))
  have adm4 : ∀ (α β γ δ : Type), Lean.Order.admissible
      (fun f : α → β → γ → δ → E σ ε Bool => ∀ a b c d, Holds look A x (f a b c d)) :=
    fun α β γ δ => Lean.Order.admissible_pi_apply _ (fun a => Lean.Order.admissible_pi_apply _ (fun b =>
      Lean.Order.admissible_pi_apply _ (fun c => Lean.Order.admissible_pi_apply _ (fun d =>
        adm (fun s _ m => Inside look A x s → Inside look A x m)))))
  have adm6 : Lean.Order.admissible (fun f : Ty → Ty → E σ ε Bool => ∀ a b s r m, f a b s = some (.ok r, m) →
      Root (B s) a → Root (B s) b → Inside look A x s → Inside look A x m) :=
    Lean.Order.admissible_pi_apply _ (fun a => Lean.Order.admissible_pi_apply _ (fun b =>
      adm (fun s _ m => Root (B s) a → Root (B s) b → Inside look A x s → Inside look A x m)))
  refine «types».«unify».fixpoint_induct h
    (motive_1 := fun f => ∀ a b, Holds look A x (f a b))
    (motive_2 := fun f => ∀ a b, Holds look A x (f a b))
    (motive_3 := fun f => ∀ a b, Holds look A x (f a b))
    (motive_4 := fun f => ∀ a b, Holds look A x (f a b))
    (motive_5 := fun f => ∀ a b, Holds look A x (f a b))
    (motive_6 := fun f => ∀ a b s r m, f a b s = some (.ok r, m) →
      Root (B s) a → Root (B s) b → Inside look A x s → Inside look A x m)
    (motive_7 := fun f => ∀ a b, Holds look A x (f a b))
    (motive_8 := fun f => ∀ a b, Holds look A x (f a b))
    (motive_9 := fun f => ∀ a b c d, Holds look A x (f a b c d))
    (motive_10 := fun f => ∀ a b c, Holds look A x (f a b c))
    (motive_11 := fun f => ∀ a b, Holds look A x (f a b))
    (motive_12 := fun f => ∀ a b, Holds look A x (f a b))
    (adm1 _ _) (adm1 _ _) (adm1 _ _) (adm1 _ _) (adm1 _ _) adm6 (adm1 _ _) (adm1 _ _)
    (adm4 _ _ _ _) (adm3 _ _ _) (adm1 _ _) (adm1 _ _)
    ?h1 ?h2 ?h3 ?h4 ?unify ?other ?h7 ?h8 ?h9 ?h10 ?h11 ?h12
  case unify =>
    intro unifyOther ih first second s a m run inside
    simp only [bind_pure, pure_bind, bind_gives] at run
    obtain ⟨a', n1, one, b', n2, two, run⟩ := run
    obtain ⟨rfl, first'⟩ := prune_gives store _ _ _ _ one
    obtain ⟨rfl, second'⟩ := prune_gives store _ _ _ _ two
    cases a' with
    | «TVar» id =>
      simp only [bind_pure] at run
      exact unifyVar_holds store no_blank id b' _ _ _ (first'.root id rfl) second'.root run inside
    | _ =>
      simp only [bind_pure] at run
      exact ih _ _ _ _ _ run first'.root second'.root inside
  case other =>
    intro unifyRecord unifyFun unifyCon ih1 ih2 ih3 a b s r m run rootA rootB inside
    cases b with
    | «TVar» id =>
      simp only [bind_pure] at run
      exact unifyVar_holds store no_blank id a _ _ _ (rootB id rfl) rootA run inside
    | «TCon» name args =>
      simp only [bind_pure] at run
      exact ih3 _ _ _ _ _ _ run inside
    | «TRigid» name =>
      simp only [bind_pure, lifted_gives] at run
      rw [← run.2]; exact inside
    | «TFun» params result effects =>
      simp only [bind_pure] at run
      exact ih2 _ _ _ _ _ _ _ run inside
    | «TRecord» fields =>
      simp only [bind_pure] at run
      exact ih1 _ _ _ _ _ run inside
  all_goals intros
  all_goals with_reducible repeat' (first
    | intro _
    | dsimp only
    | apply Holds.bind
    | apply Holds.ite
    | exact Holds.pure _
    | exact Holds.lifted _
    | exact allEffects_holds store _
    | exact absorbInto_holds store _ _ _
    | exact givenIn_holds store _
    | solve_by_elim (maxDepth := 2)
    | split)

end

/-! ## Two types that are alike spell out the same -/

/-- What following bound variables leaves of two alike types. -/
def Same (B : Int → Option Ty) : Ty → Ty → Prop
  | .«TVar» v, .«TVar» w => v = w
  | .«TRigid» n, .«TRigid» m => n = m
  | .«TCon» n a, .«TCon» m b => n = m ∧ Alike B (.args a) (.args b)
  | .«TFun» p r _, .«TFun» q s _ => Alike B (.tys p) (.tys q) ∧ Alike B (.ty r) (.ty s)
  | .«TRecord» a, .«TRecord» b => Alike B (.fields a) (.fields b)
  | _, _ => False

theorem Same.self (B) (t : Ty) : Same B t t := by
  cases t <;> simp [Same] <;> first | exact .refl _ | exact ⟨.refl _, .refl _⟩

theorem alike_roots {B i j} (h : Alike B i j) : ∀ a b a' b', i = .ty a → j = .ty b → Chain B a a' → Chain B b b' →
    Same B a' b' := by
  induction h with
  | refl i =>
    intro a b a' b' one two first second
    rw [one] at two
    cases two
    rw [Chain.same first second]
    exact Same.self _ _
  | left bound _ ih =>
    intro a b a' b' one two first second
    cases one; cases two
    cases first with
    | other no => exact absurd rfl (no _)
    | unbound none => rw [bound] at none; cases none
    | bound bound' chain =>
      rw [bound] at bound'; cases bound'
      exact ih _ _ _ _ rfl rfl chain second
  | right bound _ ih =>
    intro a b a' b' one two first second
    cases one; cases two
    cases second with
    | other no => exact absurd rfl (no _)
    | unbound none => rw [bound] at none; cases none
    | bound bound' chain =>
      rw [bound] at bound'; cases bound'
      exact ih _ _ _ _ rfl rfl first chain
  | con parts =>
    intro a b a' b' one two first second
    cases one; cases two
    cases first; cases second
    exact ⟨rfl, parts⟩
  | fn params result =>
    intro a b a' b' one two first second
    cases one; cases two
    cases first; cases second
    exact ⟨params, result⟩
  | record parts =>
    intro a b a' b' one two first second
    cases one; cases two
    cases first; cases second
    exact parts
  | effects => intro a b a' b' one; cases one
  | type => intro a b a' b' one; cases one
  | tysCons => intro a b a' b' one; cases one
  | argsCons => intro a b a' b' one; cases one
  | fieldsCons => intro a b a' b' one; cases one

section
variable {σ ε : Type} {h : «types».«Types».Ops σ ε} {look : σ → Int → Var} (store : Store h look)
include store

local notation "B" => binds look

/-- A run of `alike` changes nothing, and does not say `false` of two alike types. -/
def Agrees (i : Item) (j : Item) (x : E σ ε Bool) : Prop :=
  ∀ s a m, x s = some (.ok a, m) → m = s ∧ (Alike (B s) i j → a = true)

omit store in
theorem Agrees.says (i j : Item) (x : Bool) (right : ∀ C : Int → Option Ty, Alike C i j → x = true) :
    Agrees (look := look) i j (pure x : E σ ε Bool) := by
  intro s a m run
  rw [pure_gives] at run
  exact ⟨run.2.symm, fun alike => run.1 ▸ right _ alike⟩

omit store in
theorem Agrees.both {i j i1 j1 i2 j2 : Item} {x y : E σ ε Bool}
    (first : Agrees (look := look) i1 j1 x) (second : Agrees (look := look) i2 j2 y)
    (parts : ∀ C : Int → Option Ty, Alike C i j → Alike C i1 j1 ∧ Alike C i2 j2) :
    Agrees (look := look) i j (x >>= fun b => if b = true then y else pure false) := by
  intro s a m run
  rw [bind_gives] at run
  obtain ⟨b, n, one, run⟩ := run
  obtain ⟨rfl, one⟩ := first _ _ _ one
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, pure_gives] at run
    exact ⟨run.2.symm, fun alike => absurd (one (parts _ alike).1) (by simp)⟩
  | true =>
    simp only [ite_true] at run
    obtain ⟨same, two⟩ := second _ _ _ run
    exact ⟨same, fun alike => two (parts _ alike).2⟩

theorem alike_agrees : ∀ a b, Agrees (look := look) (.ty a) (.ty b) («claims».«alike» h a b) := by
  have adm2 : ∀ (α β : Type) (i : α → β → Item) (j : α → β → Item),
      Lean.Order.admissible (fun f : α → β → E σ ε Bool => ∀ a b, Agrees (look := look) (i a b) (j a b) (f a b)) :=
    fun α β i j => Lean.Order.admissible_pi_apply _ (fun a => Lean.Order.admissible_pi_apply _ (fun b =>
      adm (fun s r m => m = s ∧ (Alike (B s) (i a b) (j a b) → r = true))))
  refine «claims».«alike».fixpoint_induct h
    (motive_1 := fun f => ∀ x y, Agrees (look := look) (.ty x) (.ty y) (f x y))
    (motive_2 := fun f => ∀ x y, Agrees (look := look) (.fields x) (.fields y) (f x y))
    (motive_3 := fun f => ∀ x y, Agrees (look := look) (.tys x) (.tys y) (f x y))
    (motive_4 := fun f => ∀ x y, Agrees (look := look) (.args x) (.args y) (f x y))
    (motive_5 := fun f => ∀ x y, Agrees (look := look) (.arg x) (.arg y) (f x y))
    (adm2 _ _ _ _) (adm2 _ _ _ _) (adm2 _ _ _ _) (adm2 _ _ _ _) (adm2 _ _ _ _) ?_ ?_ ?_ ?_ ?_
  case refine_1 =>
    intro alike alikeFields alikeAll alikeArguments ih1 ih2 ih3 ih4 x y s a m run
    simp only [bind_pure, pure_bind, bind_gives] at run
    obtain ⟨a', n1, one, b', n2, two, run⟩ := run
    obtain ⟨rfl, first⟩ := prune_gives store _ _ _ _ one
    obtain ⟨rfl, second⟩ := prune_gives store _ _ _ _ two
    have shape : Alike (B n2) (.ty x) (.ty y) → Same (B n2) a' b' :=
      fun alike => alike_roots alike _ _ _ _ rfl rfl first second
    cases a' <;> cases b' <;> simp only [bind_pure, pure_gives] at run <;>
      try (exact ⟨run.2.symm, fun alike => absurd (shape alike) (by simp only [Same]; exact not_false)⟩)
    case TVar.TVar =>
      refine ⟨run.2.symm, fun alike => ?_⟩
      rw [← run.1]; exact beq_iff_eq.2 (shape alike)
    case TRigid.TRigid =>
      refine ⟨run.2.symm, fun alike => ?_⟩
      rw [← run.1]; exact beq_iff_eq.2 (shape alike)
    case TCon.TCon n args k theirs =>
      cases names : n == k with
      | false =>
        simp only [names, Bool.false_eq_true, ite_false, pure_gives] at run
        refine ⟨run.2.symm, fun alike => ?_⟩
        rw [(shape alike).1] at names; simp at names
      | true =>
        simp only [names, ite_true, bind_pure] at run
        have later := ih4 _ _ _ _ _ run
        exact ⟨later.1, fun alike => later.2 (shape alike).2⟩
    case TFun.TFun p r e q t f =>
      simp only [bind_gives] at run
      obtain ⟨all, n3, checked, run⟩ := run
      have params := ih3 _ _ _ _ _ checked
      obtain ⟨rfl, params⟩ := params
      cases all with
      | false =>
        simp only [Bool.false_eq_true, ite_false, pure_gives] at run
        exact ⟨run.2.symm, fun alike => absurd (params (shape alike).1) (by simp)⟩
      | true =>
        simp only [ite_true, bind_pure] at run
        have later := ih1 _ _ _ _ _ run
        exact ⟨later.1, fun alike => later.2 (shape alike).2⟩
    case TRecord.TRecord fields theirs =>
      have later := ih2 _ _ _ _ _ run
      exact ⟨later.1, fun alike => later.2 (shape alike)⟩
  case refine_2 =>
    intro alike alikeFields ih1 ih2 x y
    cases x with
    | nil =>
      cases y with
      | nil => exact Agrees.says _ _ true (fun _ _ => rfl)
      | cons g ys => exact Agrees.says _ _ false (fun _ alike => by cases alike)
    | cons f xs =>
      obtain ⟨name, x⟩ := f
      cases y with
      | nil => exact Agrees.says _ _ false (fun _ alike => by cases alike)
      | cons g ys =>
        obtain ⟨other, y⟩ := g
        have parts : ∀ C, Alike C (.fields (.«Field» name x :: xs)) (.fields (.«Field» other y :: ys)) →
            name = other ∧ Alike C (.ty x) (.ty y) ∧ Alike C (.fields xs) (.fields ys) := by
          intro C alike
          cases alike with
          | refl => exact ⟨rfl, .refl _, .refl _⟩
          | fieldsCons a b => exact ⟨rfl, a, b⟩
        cases names : name == other with
        | false =>
          have : Agrees (look := look) (.fields (.«Field» name x :: xs)) (.fields (.«Field» other y :: ys))
              (pure false : E σ ε Bool) :=
            Agrees.says _ _ false (fun _ alike => by rw [(parts _ alike).1] at names; simp at names)
          simpa [names] using this
        | true =>
          have := Agrees.both (ih1 x y) (ih2 xs ys)
            (i := .fields (.«Field» name x :: xs)) (j := .fields (.«Field» other y :: ys))
            (fun C alike => (parts C alike).2)
          simpa [names] using this
  case refine_3 =>
    intro alike alikeAll ih1 ih2 x y
    cases x with
    | nil =>
      cases y with
      | nil => exact Agrees.says _ _ true (fun _ _ => rfl)
      | cons g ys => exact Agrees.says _ _ false (fun _ alike => by cases alike)
    | cons x xs =>
      cases y with
      | nil => exact Agrees.says _ _ false (fun _ alike => by cases alike)
      | cons y ys =>
        have := Agrees.both (ih1 x y) (ih2 xs ys) (i := .tys (x :: xs)) (j := .tys (y :: ys))
          (fun C alike => by
            cases alike with
            | refl => exact ⟨.refl _, .refl _⟩
            | tysCons a b => exact ⟨a, b⟩)
        simpa using this
  case refine_4 =>
    intro alikeArguments alikeArgument ih1 ih2 x y
    cases x with
    | nil =>
      cases y with
      | nil => exact Agrees.says _ _ true (fun _ _ => rfl)
      | cons g ys => exact Agrees.says _ _ false (fun _ alike => by cases alike)
    | cons x xs =>
      cases y with
      | nil => exact Agrees.says _ _ false (fun _ alike => by cases alike)
      | cons y ys =>
        have := Agrees.both (ih2 x y) (ih1 xs ys) (i := .args (x :: xs)) (j := .args (y :: ys))
          (fun C alike => by
            cases alike with
            | refl => exact ⟨.refl _, .refl _⟩
            | argsCons a b => exact ⟨a, b⟩)
        simpa using this
  case refine_5 =>
    intro alike ih x y
    cases x with
    | «ArgumentType» x =>
      cases y with
      | «ArgumentType» y =>
        intro s a m run
        simp only [bind_pure] at run
        obtain ⟨same, later⟩ := ih x y _ _ _ run
        refine ⟨same, fun whole => later ?_⟩
        cases whole with
        | refl => exact .refl _
        | type inside => exact inside
      | «ArgumentEffects» e =>
        have : Agrees (look := look) (.arg (.«ArgumentType» x)) (.arg (.«ArgumentEffects» e)) (pure false : E σ ε Bool) :=
          Agrees.says _ _ false (fun _ alike => by cases alike)
        simpa using this
    | «ArgumentEffects» e =>
      cases y with
      | «ArgumentType» y =>
        have : Agrees (look := look) (.arg (.«ArgumentEffects» e)) (.arg (.«ArgumentType» y)) (pure false : E σ ε Bool) :=
          Agrees.says _ _ false (fun _ alike => by cases alike)
        simpa using this
      | «ArgumentEffects» f =>
        have : Agrees (look := look) (.arg (.«ArgumentEffects» e)) (.arg (.«ArgumentEffects» f)) (pure true : E σ ε Bool) :=
          Agrees.says _ _ true (fun _ _ => rfl)
        simpa using this
end

/-! ## The claim -/

abbrev Held := Unit × (Map Int Var × (Map Int (List Text) × (Int × (Int ×
  (Map Int (List «shapes».«EffectArgs») × Unit)))))

/-- The handler the claim gives `Types`, as `claims.trl` writes it. -/
def handler : «types».«Types».Ops Held (Empty ⊕ Empty) :=
  { «newVar» := (fun «allowed_» => do { let «id_» ← Pure.pure (← Trellis.read (fun l => l.2.2.1)); let v := (← Trellis.add (← Trellis.read (fun l => l.2.2.1)) (1 : Int)); Trellis.write (fun l => (l.1, (l.2.1, (v, l.2.2.2)))); let v := (Trellis.Map.set (← Trellis.read (fun l => l.1)) «id_» («record allowed bound».mk «allowed_» (Option.none : (Option «shapes».«Type»)))); Trellis.write (fun l => (v, l.2)); return «id_» }), «variables» := (fun _ => do { Pure.pure (← Trellis.read (fun l => l.2.2.1)) }), «variable» := (fun «id_» => do { Pure.pure (← «claims».«stored» (Trellis.Map.get (← Trellis.read (fun l => l.1)) «id_»)) }), «setVariable» := (fun «id_» «state_» => do { let v := (Trellis.Map.set (← Trellis.read (fun l => l.1)) «id_» «state_»); Trellis.write (fun l => (v, l.2)); return () }), «newMeta» := (fun _ => do { let «id_» ← Pure.pure (← Trellis.read (fun l => l.2.2.2.1)); let v := (← Trellis.add (← Trellis.read (fun l => l.2.2.2.1)) (1 : Int)); Trellis.write (fun l => (l.1, (l.2.1, (l.2.2.1, (v, l.2.2.2.2))))); return «id_» }), «meta» := (fun «id_» => do { Pure.pure (← «claims».«items» (Trellis.Map.get (← Trellis.read (fun l => l.2.1)) «id_»)) }), «setMeta» := (fun «id_» «found_» => do { let v := (Trellis.Map.set (← Trellis.read (fun l => l.2.1)) «id_» «found_»); Trellis.write (fun l => (l.1, (v, l.2.2))); return () }), «metaGiven» := (fun «id_» => do { Pure.pure (← «claims».«givenItems» (Trellis.Map.get (← Trellis.read (fun l => l.2.2.2.2.1)) «id_»)) }), «setMetaGiven» := (fun «id_» «found_» => do { let v := (Trellis.Map.set (← Trellis.read (fun l => l.2.2.2.2.1)) «id_» «found_»); Trellis.write (fun l => (l.1, (l.2.1, (l.2.2.1, (l.2.2.2.1, (v, l.2.2.2.2.2)))))); return () }) }

def look (s : Held) (v : Int) : Var :=
  match s.2.1.get v with
  | some state => state
  | none => ⟨[], none⟩

theorem stored_is (found : Option Var) : «claims».«stored» found =
    pure (match found with | some state => state | none => ⟨[], none⟩) := by
  unfold «claims».«stored»
  cases found <;> rfl

theorem lifted_run {α : Type} (a : α) (s : Held) :
    (liftM (pure a : M α) : E Held (Empty ⊕ Empty) α) s = some (.ok a, s) := rfl

theorem handler_store : Store handler look where
  variable' := by
    intro v ⟨u, l⟩
    simp only [handler, stored_is, look, bind_run, read_run, Option.bind_some, lifted_run]
  set := by
    intro v x ⟨u, l⟩ a t run
    simp only [handler, bind_pure, pure_bind, bind_run, read_run, write_run, pure_run, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq] at run
    funext w
    rw [← run.2]
    by_cases same : w = v
    · subst same; simp [look, Map.get_set_self]
    · simp [look, same, Map.get_set_other _ _ _ _ same]
  meta' := by
    intro v ⟨u, l⟩ a t run
    simp only [handler, bind_pure, pure_bind, bind_run, read_run, Option.bind_some] at run
    unfold «claims».«items» at run
    cases found : l.2.1.get v <;> simp only [found, bind_pure] at run <;> cases run <;> rfl
  setMeta := by
    intro v x ⟨u, l⟩ a t run
    simp only [handler, bind_pure, pure_bind, bind_run, read_run, write_run, pure_run, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq] at run
    funext w
    rw [← run.2]
    rfl
  metaGiven := by
    intro v ⟨u, l⟩ a t run
    simp only [handler, bind_pure, pure_bind, bind_run, read_run, Option.bind_some] at run
    unfold «claims».«givenItems» at run
    cases found : l.2.2.2.2.1.get v <;> simp only [found, bind_pure] at run <;> cases run <;> rfl
  setMetaGiven := by
    intro v x ⟨u, l⟩ a t run
    simp only [handler, bind_pure, pure_bind, bind_run, read_run, write_run, pure_run, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq] at run
    funext w
    rw [← run.2]
    rfl

theorem Proof.«claims».«unifiedAreAlike».holds : Claim.«claims».«unifiedAreAlike».holds := by
  intro variables unknowns first second _ _ run
  have goes : ∀ s a m, («types».«unify» handler first second >>= fun ok =>
      if (!ok) = true then pure true else «claims».«alike» handler first second) s = some (.ok a, m) → a = true := by
    intro s a m ran
    rw [bind_gives] at ran
    obtain ⟨ok, n, unified, ran⟩ := ran
    cases ok with
    | false =>
      simp only [Bool.not_false, ite_true, pure_gives] at ran
      exact ran.1.symm
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at ran
      have alike := (unify_says handler_store first second _ _ _ unified rfl).2
      exact (alike_agrees handler_store first second _ _ _ ran).2 alike
  change Trellis.run (handling (variables, unknowns, (0 : Int), (0 : Int), Map.empty, ())
    («types».«unify» handler first second >>= fun ok =>
      if (!ok) = true then pure true else «claims».«alike» handler first second) (fun x => nomatch x)) =
    some (.ok false) at run
  unfold Trellis.run handling at run
  simp only [ExceptT.run, ExceptT.mk] at run
  cases ran : («types».«unify» handler first second >>= fun ok =>
      if (!ok) = true then pure true else «claims».«alike» handler first second) ((), variables, unknowns, 0, 0, Map.empty, ()) with
  | none => rw [ran] at run; simp at run
  | some r =>
    obtain ⟨r, m⟩ := r
    rw [ran] at run
    cases r with
    | ok v =>
      have := goes _ _ _ ran
      subst this
      cases run
    | error why =>
      cases why with
      | stop w => cases run
      | raised w =>
        cases w with
        | inl e => cases e
        | inr e => cases e

theorem Proof.«claims».«limitsHold».holds : Claim.«claims».«limitsHold».holds := by
  intro variables unknowns x first second _ _ run
  have key : «claims».«stored» (variables.get x) = pure (look (((), variables, unknowns, 0, 0, Map.empty, ()) : Held) x) := by
    rw [stored_is]; rfl
  unfold «claims».«limitsHold» at run
  rw [key] at run
  simp only [bind_pure, pure_bind] at run
  generalize start : look (((), variables, unknowns, 0, 0, Map.empty, ()) : Held) x = was at run
  unfold «claims».«isLimited» at run
  cases bound : was.«bound» with
  | some t => simp [bound, pure_ok] at run
  | none =>
  by_cases some_allowed : decide (Trellis.length was.«allowed» > 0) = true
  case neg => simp [bound, some_allowed, pure_ok] at run
  by_cases blank : was.«allowed».contains (text "") = true
  · have found : text "" ∈ was.«allowed» := by simpa using blank
    simp [bound, some_allowed, found, pure_ok] at run
  have no_blank : text "" ∉ was.«allowed» := by simpa using blank
  simp only [bound, some_allowed, blank, bind_pure, pure_bind, Bool.not_true, Bool.false_eq_true, ite_false] at run
  have inside : Inside look was.«allowed» x (((), variables, unknowns, 0, 0, Map.empty, ()) : Held) := by
    refine ⟨.«TVar» x, .unbound (by simp [binds, start, bound]), Or.inl ⟨x, rfl, ?_⟩⟩
    rw [start]
    refine ⟨fun e => ?_, fun _ h => h⟩
    rw [e] at some_allowed
    simp [Trellis.length] at some_allowed
  have goes : ∀ a m, («types».«unify» handler first second >>= fun ok =>
      if (!ok) = true then pure true else «claims».«staysWithin» handler x was.«allowed»)
        ((), variables, unknowns, 0, 0, Map.empty, ()) = some (.ok a, m) → a = true := by
    intro a m ran
    rw [bind_gives] at ran
    obtain ⟨ok, n, unified, ran⟩ := ran
    cases ok with
    | false =>
      simp only [Bool.not_false, ite_true, pure_gives] at ran
      exact ran.1.symm
    | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at ran
    obtain ⟨t, chain, fine⟩ := unify_holds handler_store no_blank first second _ _ _ unified inside
    unfold «claims».«staysWithin» at ran
    simp only [bind_pure, pure_bind, bind_gives] at ran
    obtain ⟨u, n2, pruned, ran⟩ := ran
    obtain ⟨same, chain'⟩ := prune_gives handler_store _ _ _ _ pruned
    subst same
    have := Chain.same chain' chain
    subst this
    rcases fine with ⟨w, is, ne, sub⟩ | ⟨name, args, is, member⟩
    · subst is
      simp only [bind_pure, pure_bind, bind_gives, handler_store.variable'] at ran
      obtain ⟨now, n3, got, ran⟩ := ran
      cases got
      have more : decide (Trellis.length (look n2 w).«allowed» > 0) = true := by
        apply decide_eq_true
        cases allowed : (look n2 w).«allowed» with
        | nil => exact absurd allowed ne
        | cons _ _ => simp only [Trellis.length, Int.ofNat_eq_natCast, List.length_cons]; omega
      have all : (look n2 w).«allowed».all (fun n => was.«allowed».contains n) = true := by
        apply List.all_eq_true.2
        intro n member
        simpa using sub n member
      unfold «util».«within» at ran
      simp only [more, ite_true, all_pure, bind_pure, pure_bind, lifted_gives, pure_ok, pure_gives, bind_gives] at ran
      rw [← ran.1]; exact all
    · subst is
      have : was.«allowed».contains name = true := by simpa using member
      simp only [pure_gives] at ran
      rw [← ran.1, this]
  try simp only [if_neg no_blank] at run
  change Trellis.run (handling (variables, unknowns, (0 : Int), (0 : Int), Map.empty, ())
    («types».«unify» handler first second >>= fun ok =>
      if (!ok) = true then pure true else «claims».«staysWithin» handler x was.«allowed») (fun x => nomatch x)) =
    some (.ok false) at run
  unfold Trellis.run handling at run
  simp only [ExceptT.run, ExceptT.mk] at run
  cases ran : («types».«unify» handler first second >>= fun ok =>
      if (!ok) = true then pure true else «claims».«staysWithin» handler x was.«allowed») ((), variables, unknowns, 0, 0, Map.empty, ()) with
  | none => rw [ran] at run; simp at run
  | some r =>
    obtain ⟨r, m⟩ := r
    rw [ran] at run
    cases r with
    | ok v =>
      have := goes _ _ ran
      subst this
      cases run
    | error why =>
      cases why with
      | stop w => cases run
      | raised w =>
        cases w with
        | inl e => cases e
        | inr e => cases e
