import Model
set_option linter.unusedSimpArgs false
open Trellis

/-! Small facts about running. -/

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


abbrev TE := «typed».«TExpr»
abbrev Names := «record bound spent» (Map Text Bool) (Map Text Bool)
abbrev Paths := List (List Text)

def Bound (a : Names) (n : Text) : Prop := (a.«bound».get n).getD false = true
def Spent (a : Names) (n : Text) : Prop := (a.«spent».get n).getD false = true

/-- From `a` to `b`, the walk took account of every path in `P`. -/
def Post (a b : Names) (P : Paths) : Prop :=
  b.«bound» = a.«bound» ∧ (∀ n, Spent a n → Spent b n) ∧
    ∀ p ∈ P, p.Nodup ∧ ∀ n ∈ p, Bound a n ∧ ¬ Spent a n ∧ Spent b n

theorem post_nothing (a : Names) : Post a a [[]] := by
  refine ⟨rfl, fun _ h => h, fun p hp => ?_⟩
  simp at hp
  subst hp
  exact ⟨List.nodup_nil, by simp⟩

theorem post_then {a b c : Names} {P Q R : Paths} (one : Post a b P) (two : Post b c Q)
    (from_ : ∀ r ∈ R, ∃ p ∈ P, ∃ q ∈ Q, r = p ++ q) : Post a c R := by
  refine ⟨two.1.trans one.1, fun n h => two.2.1 n (one.2.1 n h), fun r hr => ?_⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := from_ r hr
  obtain ⟨dp, ap⟩ := one.2.2 p hp
  obtain ⟨dq, aq⟩ := two.2.2 q hq
  refine ⟨?_, fun n hn => ?_⟩
  · rw [List.nodup_append]
    refine ⟨dp, dq, fun x hx y hy same => ?_⟩
    subst same
    exact (aq x hy).2.1 (ap x hx).2.2
  · rcases List.mem_append.mp hn with h | h
    · exact ⟨(ap n h).1, (ap n h).2.1, two.2.1 n (ap n h).2.2⟩
    · have := aq n h
      refine ⟨?_, fun s => this.2.1 (one.2.1 n s), this.2.2⟩
      have bound := this.1
      unfold Bound at bound ⊢
      rwa [one.1] at bound

theorem post_either {a b1 b2 c : Names} {P Q : Paths} (one : Post a b1 P) (two : Post a b2 Q)
    (bound : c.«bound» = a.«bound») (left : ∀ n, Spent b1 n → Spent c n) (right : ∀ n, Spent b2 n → Spent c n) :
    Post a c (P ++ Q) := by
  refine ⟨bound, fun n h => left n (one.2.1 n h), fun p hp => ?_⟩
  rcases List.mem_append.mp hp with h | h
  · exact ⟨(one.2.2 p h).1, fun n hn =>
      ⟨((one.2.2 p h).2 n hn).1, ((one.2.2 p h).2 n hn).2.1, left n ((one.2.2 p h).2 n hn).2.2⟩⟩
  · exact ⟨(two.2.2 p h).1, fun n hn =>
      ⟨((two.2.2 p h).2 n hn).1, ((two.2.2 p h).2 n hn).2.1, right n ((two.2.2 p h).2 n hn).2.2⟩⟩

/-! Joining what two paths used. -/

theorem lookup_keys (n : Text) (v : Bool) : ∀ entries : List (Text × Bool), Map.lookup n entries = some v →
    n ∈ entries.map Prod.fst := by
  intro entries
  induction entries with
  | nil => intro h; cases h
  | cons first rest ih =>
    obtain ⟨k, w⟩ := first
    intro h
    unfold Map.lookup at h
    split at h
    · rename_i same; simp [same]
    · exact List.mem_cons_of_mem _ (ih h)

theorem marking (keys : List Text) : ∀ start : Map Text Bool, ∃ made,
    Trellis.fold (m := M) keys start (fun found_ name_ => do pure (Map.set found_ name_ true)) = pure made ∧
      (∀ n, (start.get n).getD false = true → (made.get n).getD false = true) ∧
      (∀ n ∈ keys, (made.get n).getD false = true) := by
  induction keys with
  | nil => intro start; exact ⟨start, rfl, fun _ h => h, by simp⟩
  | cons key rest ih =>
    intro start
    obtain ⟨made, is, kept, all⟩ := ih (start.set key true)
    refine ⟨made, ?_, fun n h => kept n ?_, fun n hn => ?_⟩
    · simp only [Trellis.fold] at is ⊢
      simpa [List.foldlM_cons] using is
    · by_cases same : n = key
      · subst same; simp [Map.get_set_self]
      · rw [Map.get_set_other _ _ _ _ same]; exact h
    · rcases List.mem_cons.mp hn with rfl | h
      · exact kept _ (by simp [Map.get_set_self])
      · exact all n h

theorem both_has (first second made : Map Text Bool) (run : «linear».«both» first second = some (.ok made)) :
    (∀ n, (first.get n).getD false = true → (made.get n).getD false = true) ∧
      (∀ n, (second.get n).getD false = true → (made.get n).getD false = true) := by
  obtain ⟨made', is, kept, all⟩ := marking second.keys first
  unfold «linear».«both» at run
  simp only [is, bind_pure, pure_bind, pure_ok] at run
  subst run
  refine ⟨kept, fun n h => all n ?_⟩
  cases found : second.get n with
  | none => rw [found] at h; cases h
  | some v => exact lookup_keys n v _ found

/-! The walk, for any handlers that keep the names, follow no variable and do not
let an abort give a value. -/

structure Handlers (σ ε : Type) where
  flow : «linear».«Flow».Ops σ ε
  types : «types».«Types».Ops σ ε
  abort : «world».«Abort».Ops σ ε
  view : σ → Names
  names : ∀ s, flow.«names» () s = some (.ok (view s), s)
  setNames : ∀ n s, ∃ t, flow.«setNames» n s = some (.ok (), t) ∧ view t = n
  seen : ∀ k s b t, flow.«seen» k s = some (.ok b, t) → view t = view s
  see : ∀ k s t, flow.«see» k s = some (.ok (), t) → view t = view s
  handled : ∀ c s t, flow.«handled» c s = some (.ok (), t) → view t = view s
  given : ∀ g s t, flow.«given» g s = some (.ok (), t) → view t = view s
  unfilled : ∀ at_, types.«variable» at_ = pure («record allowed bound».mk [] none)
  aborts : ∀ path line message s r t, abort.«abort» path line message s ≠ some (.ok r, t)

variable {σ ε : Type} (H : Handlers σ ε)

theorem lifted_value {α : Type} (v : α) : @liftM M (E σ ε) _ α (some (.ok v)) = pure v := by
  funext s; rfl

theorem lifted_pure {α : Type} (v : α) : @liftM M (E σ ε) _ α (pure v) = pure v := by
  funext s; rfl

theorem lift_state {α : Type} {x : M α} {a : α} {s t : σ}
    (h : (liftM x : E σ ε α) s = some (.ok a, t)) : t = s := by
  rw [lift_run] at h
  cases x with
  | none => cases h
  | some r => cases r <;> cases h <;> rfl

theorem prune_is (t : «shapes».«Type») : («types».«prune» H.types t : E σ ε «shapes».«Type») = pure t := by
  rw [«types».«prune».eq_def]
  cases t <;> try rfl
  simp only [H.unfilled, pure_bind, bind_pure]
  rw [«types».«followed».eq_def]

theorem stops (path : Text) (line : Int) (message : Text) (s t : σ) (r : Unit) :
    (Trellis.stopped (H.abort.«abort» path line message) : E σ ε Unit) s ≠ some (.ok r, t) := by
  intro h
  unfold Trellis.stopped at h
  obtain ⟨x, _, _, _⟩ := then_ok h
  exact x.elim

theorem holds_once (unions rigid : Map Text Bool) (args : List «shapes».«Argument») (s t : σ) (b : Bool)
    (run : («linear».«holds» H.types unions rigid (.«TCon» (text "once") args) : E σ ε Bool) s =
      some (.ok b, t)) : b = true ∧ t = s := by
  rw [«linear».«holds».eq_def] at run
  have once : (text "once" == text "once") = true := by simp
  simp only [prune_is, pure_bind, bind_pure, once, if_true, pure_run] at run
  cases run
  exact ⟨rfl, rfl⟩

theorem use_post (walk : _) (line : Int) (name : Text) (s t : σ)
    (run : («linear».«use» H.flow H.abort walk line name : E σ ε Unit) s = some (.ok (), t)) :
    Post (H.view s) (H.view t) [[name]] := by
  unfold «linear».«use» at run
  obtain ⟨names, s1, asked, run⟩ := then_ok run
  rw [H.names] at asked
  cases asked
  have marked : ∀ found : Option Bool, «linear».«marked» found = pure (found.getD false) := by
    intro found
    unfold «linear».«marked»
    cases found <;> rfl
  simp only [marked, lifted_pure, pure_bind, bind_pure] at run
  have bound : Bound (H.view s) name := by
    unfold Bound
    cases b : ((H.view s).«bound».get name).getD false with
    | true => rfl
    | false =>
      rw [b] at run
      simp only [Bool.not_false, if_true] at run
      obtain ⟨_, _, stopped, _⟩ := then_ok run
      exact absurd stopped (stops H _ _ _ _ _ _)
  have fresh : ¬ Spent (H.view s) name := by
    unfold Spent
    cases b : ((H.view s).«spent».get name).getD false with
    | false => simp
    | true =>
      unfold Bound at bound
      rw [bound, b] at run
      simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true] at run
      obtain ⟨_, _, stopped, _⟩ := then_ok run
      exact absurd stopped (stops H _ _ _ _ _ _)
  have unspent : ((H.view s).«spent».get name).getD false = false := by
    unfold Spent at fresh
    simpa using fresh
  unfold Bound at bound
  rw [bound, unspent] at run
  simp only [Bool.not_true, Bool.false_eq_true, if_false] at run
  unfold Bound at *
  replace bound : Bound (H.view s) name := bound
  obtain ⟨_, s4, set, run⟩ := then_ok run
  obtain ⟨t', put, seen⟩ := H.setNames («record bound spent».mk (H.view s).«bound»
    ((H.view s).«spent».set name true)) s
  rw [put] at set
  cases set
  rw [pure_run] at run
  cases run
  rw [seen]
  refine ⟨rfl, fun n h => ?_, fun p hp => ?_⟩
  · unfold Spent at h ⊢
    by_cases same : n = name
    · subst same; simp [Map.get_set_self]
    · simpa [Map.get_set_other _ _ _ _ same] using h
  · simp at hp
    subst hp
    refine ⟨by simp, fun n hn => ?_⟩
    simp at hn
    subst hn
    exact ⟨bound, fresh, by simp [Spent, Map.get_set_self]⟩

/-! What the claim's `paths` says, one step at a time. -/

def Walks (e : TE) : Prop :=
  ∀ (walk : _) (s t : σ) (P : Paths),
    («linear».«expr» H.flow H.types H.abort walk e : E σ ε Unit) s = some (.ok (), t) →
    «claims».«paths» e = some (.ok (some P)) → Post (H.view s) (H.view t) P

theorem andThen_is (one two : Option Paths) (R : Paths)
    (run : «claims».«andThen» one two = some (.ok (some R))) :
    ∃ P Q, one = some P ∧ two = some Q ∧ ∀ r ∈ R, ∃ p ∈ P, ∃ q ∈ Q, r = p ++ q := by
  unfold «claims».«andThen» at run
  cases one with
  | none => simp [pure_ok] at run
  | some P =>
    cases two with
    | none => simp [pure_ok] at run
    | some Q =>
      simp only [bind_pure, pure_bind] at run
      obtain ⟨made, joining, run⟩ := (bind_ok _ _ _).mp run
      rw [pure_ok] at run
      simp only [Except.ok.injEq, Option.some.injEq] at run
      subst run
      refine ⟨P, Q, rfl, rfl, ?_⟩
      have : ∀ (n : Nat) (made : Paths), «claims».«joined» P Q n = some (.ok made) →
          ∀ r ∈ made, ∃ p ∈ P, ∃ q ∈ Q, r = p ++ q := by
        intro n
        induction k : P.length - n generalizing n with
        | zero =>
          intro made run r hr
          have high : (n : Int) ≥ Trellis.length P := by
            unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
          rw [«claims».«joined».eq_def] at run
          simp [high, pure_ok] at run
          subst run
          cases hr
        | succ k more =>
          intro made run r hr
          have small : n < P.length := by omega
          have low : ¬ (n : Int) < 0 := by omega
          have high : ¬ (n : Int) ≥ Trellis.length P := by
            unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
          rw [«claims».«joined».eq_def] at run
          have mapped : Trellis.map (m := M) Q (fun rest_ => do
                pure ((← Trellis.index P (n : Int)) ++ rest_)) = pure (Q.map (fun q => P[n] ++ q)) := by
            unfold Trellis.map
            have : ∀ l : Paths, l.mapM (fun rest_ => do pure ((← Trellis.index P (n : Int)) ++ rest_)) =
                pure (l.map (fun q => P[n] ++ q)) := by
              intro l
              induction l with
              | nil => rfl
              | cons first rest ih =>
                rw [List.mapM_cons, ih, index_of P n _ (List.getElem?_eq_getElem small)]
                rfl
            exact this Q
          simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure, mapped] at run
          obtain ⟨n', add, run⟩ := (bind_ok _ _ _).mp run
          have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
          subst this
          obtain ⟨others, rest, run⟩ := (bind_ok _ _ _).mp run
          rw [pure_ok] at run
          subst run
          rcases List.mem_append.mp hr with h | h
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
            exact ⟨_, List.getElem_mem small, q, hq, rfl⟩
          · exact more (n + 1) (by omega) others rest r h
      exact this 0 made joining

theorem expr_exprs (walk : _) (items : List TE) (each : ∀ e ∈ items, Walks H e) :
    ∀ (n : Nat) (s t : σ) (P : Paths),
      («linear».«exprs» H.flow H.types H.abort walk items n : E σ ε Unit) s = some (.ok (), t) →
      «claims».«inTurn» items n = some (.ok (some P)) → Post (H.view s) (H.view t) P := by
  intro n
  induction k : items.length - n generalizing n with
  | zero =>
    intro s t P run found
    have high : (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«exprs».eq_def] at run
    rw [«claims».«inTurn».eq_def] at found
    simp [high, pure_ok, pure_run] at run found
    subst run found
    exact post_nothing _
  | succ k more =>
    intro s t P run found
    have small : n < items.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«exprs».eq_def] at run
    rw [«claims».«inTurn».eq_def] at found
    simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of items n _ (List.getElem?_eq_getElem small), ok_bind] at run found
    simp only [lifted_value, pure_bind] at run
    obtain ⟨_, s1, first, run⟩ := then_ok run
    obtain ⟨n', s2, add, run⟩ := then_ok run
    obtain ⟨_, s3, rest, run⟩ := then_ok run
    rw [pure_run] at run
    cases run
    have same := lift_state add
    subst same
    have := add_ok _ _ _ (lift_eq add)
    have : n' = ((n + 1 : Nat) : Int) := by omega
    subst this
    obtain ⟨here, asked, found⟩ := (bind_ok _ _ _).mp found
    obtain ⟨next, add', found⟩ := (bind_ok _ _ _).mp found
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add'; omega
    subst this
    obtain ⟨later, asked', found⟩ := (bind_ok _ _ _).mp found
    obtain ⟨A, B, hA, hB, from_⟩ := andThen_is _ _ _ found
    subst hA hB
    exact post_then (each _ (List.getElem_mem small) walk s _ A first asked)
      (more (n + 1) (by omega) _ _ B rest asked') from_

theorem expr_fields (walk : _) (items : List «typed».«TFieldValue») (each : ∀ x ∈ items, ∀ n e, x = .«TFieldValue» n e → Walks H e) :
    ∀ (n : Nat) (s t : σ) (P : Paths),
      («linear».«fields» H.flow H.types H.abort walk items n : E σ ε Unit) s = some (.ok (), t) →
      «claims».«inFields» items n = some (.ok (some P)) → Post (H.view s) (H.view t) P := by
  intro n
  induction k : items.length - n generalizing n with
  | zero =>
    intro s t P run found
    have high : (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«fields».eq_def] at run
    rw [«claims».«inFields».eq_def] at found
    simp [high, pure_ok, pure_run] at run found
    subst run found
    exact post_nothing _
  | succ k more =>
    intro s t P run found
    have small : n < items.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«fields».eq_def] at run
    rw [«claims».«inFields».eq_def] at found
    simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of items n _ (List.getElem?_eq_getElem small), ok_bind] at run found
    cases item : items[n] with
    | _ tag value =>
    rw [item] at run found
    simp only [bind_pure, pure_bind] at run found
    simp only [lifted_value, pure_bind] at run
    obtain ⟨_, s1, first, run⟩ := then_ok run
    obtain ⟨n', s2, add, run⟩ := then_ok run
    obtain ⟨_, s3, rest, run⟩ := then_ok run
    rw [pure_run] at run
    cases run
    have same := lift_state add
    subst same
    have := add_ok _ _ _ (lift_eq add)
    have : n' = ((n + 1 : Nat) : Int) := by omega
    subst this
    obtain ⟨here, asked, found⟩ := (bind_ok _ _ _).mp found
    obtain ⟨next, add', found⟩ := (bind_ok _ _ _).mp found
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add'; omega
    subst this
    obtain ⟨later, asked', found⟩ := (bind_ok _ _ _).mp found
    obtain ⟨A, B, hA, hB, from_⟩ := andThen_is _ _ _ found
    subst hA hB
    exact post_then (each _ (List.getElem_mem small) tag value item walk s _ A first asked)
      (more (n + 1) (by omega) _ _ B rest asked') from_

theorem expr_items (walk : _) (items : List «typed».«TItem») (each : ∀ x ∈ items, ∀ n e, x = .«TItem» n e → Walks H e) :
    ∀ (n : Nat) (s t : σ) (P : Paths),
      («linear».«listItems» H.flow H.types H.abort walk items n : E σ ε Unit) s = some (.ok (), t) →
      «claims».«inItems» items n = some (.ok (some P)) → Post (H.view s) (H.view t) P := by
  intro n
  induction k : items.length - n generalizing n with
  | zero =>
    intro s t P run found
    have high : (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«listItems».eq_def] at run
    rw [«claims».«inItems».eq_def] at found
    simp [high, pure_ok, pure_run] at run found
    subst run found
    exact post_nothing _
  | succ k more =>
    intro s t P run found
    have small : n < items.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«listItems».eq_def] at run
    rw [«claims».«inItems».eq_def] at found
    simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of items n _ (List.getElem?_eq_getElem small), ok_bind] at run found
    cases item : items[n] with
    | _ tag value =>
    rw [item] at run found
    simp only [bind_pure, pure_bind] at run found
    simp only [lifted_value, pure_bind] at run
    obtain ⟨_, s1, first, run⟩ := then_ok run
    obtain ⟨n', s2, add, run⟩ := then_ok run
    obtain ⟨_, s3, rest, run⟩ := then_ok run
    rw [pure_run] at run
    cases run
    have same := lift_state add
    subst same
    have := add_ok _ _ _ (lift_eq add)
    have : n' = ((n + 1 : Nat) : Int) := by omega
    subst this
    obtain ⟨here, asked, found⟩ := (bind_ok _ _ _).mp found
    obtain ⟨next, add', found⟩ := (bind_ok _ _ _).mp found
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add'; omega
    subst this
    obtain ⟨later, asked', found⟩ := (bind_ok _ _ _).mp found
    obtain ⟨A, B, hA, hB, from_⟩ := andThen_is _ _ _ found
    subst hA hB
    exact post_then (each _ (List.getElem_mem small) tag value item walk s _ A first asked)
      (more (n + 1) (by omega) _ _ B rest asked') from_


theorem post_weaker {a b : Names} {P : Paths} (h : Post a b P) : Post a b [[]] :=
  ⟨h.1, h.2.1, fun p hp => by
    simp at hp
    subst hp
    exact ⟨List.nodup_nil, by simp⟩⟩

/-! Looking at a type changes nothing. -/

abbrev Unions := Map Text Bool

theorem marked_is (found : Option Bool) : «linear».«marked» found = pure (found.getD false) := by
  unfold «linear».«marked»
  cases found <;> rfl

theorem holds_keeps (unions rigid : Unions) (kind : «shapes».«Type») : ∀ (s t : σ) (b : Bool),
    («linear».«holds» H.types unions rigid kind : E σ ε Bool) s = some (.ok b, t) → t = s := by
  induction h : sizeOf kind using Nat.strongRecOn generalizing kind with
  | _ size ih =>
    intro s t b run
    subst h
    rw [«linear».«holds».eq_def] at run
    simp only [prune_is, pure_bind, bind_pure] at run
    cases kind with
    | «TVar» _ => simp only [pure_run] at run; cases run; rfl
    | «TRigid» name => simp only [marked_is, lifted_pure, pure_run] at run; cases run; rfl
    | «TFun» _ _ _ => simp only [pure_run] at run; cases run; rfl
    | «TCon» name args =>
      simp only at run
      have among : ∀ (n : Nat) (s t : σ) (b : Bool),
          («linear».«anyArgument» H.types unions rigid args n : E σ ε Bool) s = some (.ok b, t) → t = s := by
        intro n
        induction k : args.length - n generalizing n with
        | zero =>
          intro s t b run
          have high : (n : Int) ≥ Trellis.length args := by
            unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
          rw [«linear».«anyArgument».eq_def] at run
          simp [high, pure_run] at run
          exact run.2.symm
        | succ k more =>
          intro s t b run
          have small : n < args.length := by omega
          have low : ¬ (n : Int) < 0 := by omega
          have high : ¬ (n : Int) ≥ Trellis.length args := by
            unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
          rw [«linear».«anyArgument».eq_def] at run
          simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
            index_of args n _ (List.getElem?_eq_getElem small), lifted_value] at run
          obtain ⟨here, u, first, run⟩ := then_ok run
          have : u = s := by
            cases e : args[n] with
            | «ArgumentType» inner =>
              rw [e] at first
              simp only [bind_pure, pure_bind] at first
              have member : «shapes».«Argument».«ArgumentType» inner ∈ args := e ▸ List.getElem_mem small
              have := List.sizeOf_lt_of_mem member
              exact ih (sizeOf inner) (by simp at this ⊢; omega) inner rfl _ _ _ first
            | «ArgumentEffects» _ =>
              rw [e] at first
              simp only [pure_run] at first
              cases first
              rfl
          subst this
          cases here with
          | true =>
            simp only [if_true] at run
            rw [pure_run] at run
            cases run
            rfl
          | false =>
            simp only [Bool.false_eq_true, if_false, bind_pure, pure_bind] at run
            obtain ⟨n', v, add, run⟩ := then_ok run
            have := lift_state add
            subst this
            have := add_ok _ _ _ (lift_eq add)
            have : n' = ((n + 1 : Nat) : Int) := by omega
            subst this
            exact more (n + 1) (by omega) _ _ _ run
      cases once : name == text "once" with
      | true =>
        rw [once] at run
        simp only [if_true, pure_bind] at run
        rw [pure_run] at run
        cases run
        rfl
      | false =>
        rw [once] at run
        simp only [Bool.false_eq_true, if_false, bind_pure, pure_bind] at run
        obtain ⟨some_, u, first, run⟩ := then_ok run
        have := among 0 _ _ _ first
        subst this
        cases some_ <;> simp [marked_is, lifted_pure, pure_run] at run <;> exact run.2.symm
    | «TRecord» fields =>
      simp only at run
      have among : ∀ (n : Nat) (s t : σ) (b : Bool),
          («linear».«anyField» H.types unions rigid fields n : E σ ε Bool) s = some (.ok b, t) → t = s := by
        intro n
        induction k : fields.length - n generalizing n with
        | zero =>
          intro s t b run
          have high : (n : Int) ≥ Trellis.length fields := by
            unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
          rw [«linear».«anyField».eq_def] at run
          simp [high, pure_run] at run
          exact run.2.symm
        | succ k more =>
          intro s t b run
          have small : n < fields.length := by omega
          have low : ¬ (n : Int) < 0 := by omega
          have high : ¬ (n : Int) ≥ Trellis.length fields := by
            unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
          rw [«linear».«anyField».eq_def] at run
          simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
            index_of fields n _ (List.getElem?_eq_getElem small), lifted_value] at run
          obtain ⟨here, u, first, run⟩ := then_ok run
          have : u = s := by
            cases e : fields[n] with
            | «Field» name inner =>
              rw [e] at first
              simp only [bind_pure, pure_bind] at first
              have member : «shapes».«Field».«Field» name inner ∈ fields := e ▸ List.getElem_mem small
              have := List.sizeOf_lt_of_mem member
              exact ih (sizeOf inner) (by simp at this ⊢; omega) inner rfl _ _ _ first
          subst this
          cases here with
          | true =>
            simp only [if_true] at run
            rw [pure_run] at run
            cases run
            rfl
          | false =>
            simp only [Bool.false_eq_true, if_false, bind_pure, pure_bind] at run
            obtain ⟨n', v, add, run⟩ := then_ok run
            have := lift_state add
            subst this
            have := add_ok _ _ _ (lift_eq add)
            have : n' = ((n + 1 : Nat) : Int) := by omega
            subst this
            exact more (n + 1) (by omega) _ _ _ run
      exact among 0 _ _ _ run

theorem pure_state {α : Type} {a b : α} {s t : σ} (h : (pure a : E σ ε α) s = some (.ok b, t)) : a = b ∧ t = s := by
  cases h; exact ⟨rfl, rfl⟩

/-- Noting what an operation is given leaves the names alone. -/
theorem given_keeps (walk : _) (line : Int) (id : Text) (op : Int) (types : List «shapes».«Type») :
    ∀ (n : Nat) (s t : σ),
      («linear».«given» H.flow H.types walk line id op types n : E σ ε Unit) s = some (.ok (), t) →
      H.view t = H.view s := by
  intro n
  induction m : types.length - n generalizing n with
  | zero =>
    intro s t run
    have high : (n : Int) ≥ Trellis.length types := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«given».eq_def] at run
    simp [high, pure_run] at run
    subst run
    rfl
  | succ m more =>
    intro s t run
    have small : n < types.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length types := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have rest : ∀ u v : σ,
        (do
          let next ← (liftM (Trellis.add (n : Int) (1 : Int)) : E σ ε Int)
          «linear».«given» H.flow H.types walk line id op types next
          pure ()) u = some (.ok (), v) → H.view v = H.view u := by
      intro u v h
      obtain ⟨n', s1, add, h⟩ := then_ok h
      have keep := lift_state add
      subst keep
      have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ (lift_eq add); omega
      subst this
      obtain ⟨_, s2, again, h⟩ := then_ok h
      obtain ⟨_, rfl⟩ := pure_state h
      exact more (n + 1) (by omega) _ _ again
    rw [«linear».«given».eq_def] at run
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of types n _ (List.getElem?_eq_getElem small), lifted_value] at run
    obtain ⟨is, s1, asked, run⟩ := then_ok run
    unfold «linear».«linear» at asked
    try simp only [bind_pure, pure_bind] at asked
    have keep := holds_keeps H _ _ _ _ _ _ asked
    subst keep
    cases is with
    | false =>
      simp only [Bool.false_eq_true, if_false, pure_bind] at run
      exact rest _ _ run
    | true =>
      simp only [if_true, pure_bind, bind_assoc] at run
      obtain ⟨met, s2, ask, run⟩ := then_ok run
      have first := H.seen _ _ _ _ ask
      cases met with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, if_false, pure_bind] at run
        exact (rest _ _ run).trans first
      | false =>
        simp only [Bool.not_false, if_true, pure_bind, bind_assoc] at run
        obtain ⟨_, s3, noted, run⟩ := then_ok run
        obtain ⟨_, s4, told, run⟩ := then_ok run
        exact (rest _ _ run).trans ((H.given _ _ _ told).trans ((H.see _ _ _ noted).trans first))

theorem effect_keeps (w : _) (id : Text) (s t : σ) (r : _)
    (run : («world».«effectInfo» H.abort w id : E σ ε _) s = some (.ok r, t)) : t = s := by
  unfold «world».«effectInfo» at run
  cases found : Map.get w.«effects» id <;> rw [found] at run <;> try simp only [bind_pure, pure_bind] at run
  · unfold Trellis.stopped at run
    try simp only [bind_assoc] at run
    obtain ⟨x, _, _, _⟩ := then_ok run
    exact x.elim
  · exact (pure_state run).2

/-! Every expression the claim speaks of. -/

theorem walks (e : TE) : Walks H e := by
  induction h : sizeOf e using Nat.strongRecOn generalizing e with
  | _ size ih =>
    subst h
    intro walk s t P run found
    have sub : ∀ x : TE, sizeOf x < sizeOf e → Walks H x := fun x small => ih _ small x rfl
    cases e with
    | «TExpr» line kind coercion node =>
      rw [«linear».«expr».eq_def] at run
      rw [«claims».«paths».eq_def] at found
      simp only [bind_pure, pure_bind] at run found
      cases node with
      | «TLocal» name =>
        try simp only at run found
        obtain ⟨is, u, asked, run⟩ := then_ok run
        unfold «linear».«linear» at asked
        try simp only [bind_pure, pure_bind] at asked
        have keep := holds_keeps H _ _ _ _ _ _ asked
        subst keep
        obtain ⟨once, told, found⟩ := (bind_ok _ _ _).mp found
        cases once with
        | false =>
          simp only [Bool.false_eq_true, if_false, pure_ok, Except.ok.injEq, Option.some.injEq] at found
          subst found
          cases is with
          | true =>
            simp only [if_true] at run
            obtain ⟨_, v, used, run⟩ := then_ok run
            rw [pure_run] at run
            cases run
            exact post_weaker (use_post H _ _ _ _ _ used)
          | false =>
            simp only [Bool.false_eq_true, if_false] at run
            rw [pure_run] at run
            cases run
            exact post_nothing _
        | true =>
          simp only [if_true, pure_ok, Except.ok.injEq, Option.some.injEq] at found
          subst found
          unfold «claims».«isOnce» at told
          cases kind with
          | «TCon» constructor args =>
            simp only [bind_pure, pure_bind, pure_ok] at told
            have : constructor = text "once" := by simpa using told
            subst this
            have := (holds_once H _ _ _ _ _ _ asked).1
            subst this
            simp only [if_true] at run ⊢
            obtain ⟨_, v, used, run⟩ := then_ok run
            rw [pure_run] at run
            cases run
            exact use_post H _ _ _ _ _ used
          | _ => simp [pure_ok] at told
      | «TInt» _ => simp only [pure_run] at run; simp only [pure_ok] at found; cases run; cases found; exact post_nothing _
      | «TNum» _ => simp only [pure_run] at run; simp only [pure_ok] at found; cases run; cases found; exact post_nothing _
      | «TStr» _ => simp only [pure_run] at run; simp only [pure_ok] at found; cases run; cases found; exact post_nothing _
      | «TBool» _ => simp only [pure_run] at run; simp only [pure_ok] at found; cases run; cases found; exact post_nothing _
      | «TNullary» _ => simp only [pure_run] at run; simp only [pure_ok] at found; cases run; cases found; exact post_nothing _
      | «TConstructValue» _ _ => simp only [pure_run] at run; simp only [pure_ok] at found; cases run; cases found; exact post_nothing _
      | «TConstantRef» _ => simp only [pure_run] at run; simp only [pure_ok] at found; cases run; cases found; exact post_nothing _
      | «TFunctionRef» id types =>
        try simp only at run found
        cases types with
        | cons first rest =>
          have nonempty : (Trellis.length (first :: rest) == 0) = false := by
            simp [Trellis.length]
            omega
          simp [nonempty, pure_ok] at found
        | nil =>
          have empty : (Trellis.length ([] : List «shapes».«Type») == 0) = true := rfl
          simp only [empty, if_true, pure_ok, Except.ok.injEq, Option.some.injEq] at found
          subst found
          have silent : («linear».«instance» H.flow H.types H.abort walk line id [] : E σ ε Unit) = pure () := by
            rw [«linear».«instance».eq_def]
            simp [Trellis.map, Trellis.filter, Trellis.length, List.filterM, List.filterAuxM]
          simp only [silent, pure_bind, bind_pure, pure_run] at run
          cases run
          exact post_nothing _
      | «TLiteral» operand =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        exact sub operand (by simp; omega) _ _ _ _ one found
      | «TNot» operand =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        exact sub operand (by simp; omega) _ _ _ _ one found
      | «TNegate» operand =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        exact sub operand (by simp; omega) _ _ _ _ one found
      | «TField» record offset =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        exact sub record (by simp; omega) _ _ _ _ one found
      | «TBinary» op left right type =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        obtain ⟨_, v, two, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        obtain ⟨a, first, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨b, second, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨A, B, rfl, rfl, from_⟩ := andThen_is _ _ _ found
        exact post_then (sub left (by simp; omega) _ _ _ _ one first) (sub right (by simp; omega) _ _ _ _ two second) from_
      | «TIndex» items index =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        obtain ⟨_, v, two, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        obtain ⟨a, first, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨b, second, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨A, B, rfl, rfl, from_⟩ := andThen_is _ _ _ found
        exact post_then (sub items (by simp; omega) _ _ _ _ one first) (sub index (by simp; omega) _ _ _ _ two second) from_
      | «TClosureCall» callee args passed effects =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        obtain ⟨_, v, two, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        obtain ⟨a, first, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨b, second, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨A, B, rfl, rfl, from_⟩ := andThen_is _ _ _ found
        refine post_then (sub callee (by simp; omega) _ _ _ _ one first) ?_ from_
        refine expr_exprs H walk args (fun x member => sub x ?_) 0 _ _ _ two second
        have := List.sizeOf_lt_of_mem member
        simp
        omega
      | «TBuiltin» name args type =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        refine expr_exprs H walk args (fun x member => sub x ?_) 0 _ _ _ one found
        have := List.sizeOf_lt_of_mem member
        simp
        omega
      | «TDirect» id types args passed effects =>
        try simp only at run found
        cases types with
        | cons first rest =>
          have nonempty : (Trellis.length (first :: rest) == 0) = false := by
            simp [Trellis.length]
            omega
          simp [nonempty, pure_ok] at found
        | nil =>
          have empty : (Trellis.length ([] : List «shapes».«Type») == 0) = true := rfl
          simp only [empty, if_true, bind_pure, pure_bind] at found
          obtain ⟨_, u, one, run⟩ := then_ok run
          have walked := expr_exprs H walk args (fun x member => sub x (by
            have := List.sizeOf_lt_of_mem member
            simp
            omega)) 0 _ _ _ one found
          have silent : («linear».«instance» H.flow H.types H.abort walk line id [] : E σ ε Unit) = pure () := by
            rw [«linear».«instance».eq_def]
            simp [Trellis.map, Trellis.filter, Trellis.length, List.filterM, List.filterAuxM]
          have same : u = t := by
            have none_ : Trellis.index ([] : List «shapes».«Type») (0 : Int) = some (.error .badIndex) := rfl
            simp only [silent, pure_bind, bind_pure] at run
            split at run
            · rw [none_] at run
              obtain ⟨x, v, impossible, _⟩ := then_ok run
              cases impossible
            · simp only [if_false, Bool.false_eq_true, pure_bind, bind_pure, pure_run] at run
              cases run
              rfl
          subst same
          exact walked
      | «TPerform» effect index resumes args types =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        obtain ⟨_, v, two, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        rw [given_keeps H walk _ _ _ _ 0 _ _ two]
        refine expr_exprs H walk args (fun x member => sub x ?_) 0 _ _ _ one found
        have := List.sizeOf_lt_of_mem member
        simp
        omega
      | «TConstruct» tag args =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        refine expr_exprs H walk args (fun x member => sub x ?_) 0 _ _ _ one found
        have := List.sizeOf_lt_of_mem member
        simp
        omega
      | «TListValue» items =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        refine expr_items H walk items (fun x member n e is => sub e ?_) 0 _ _ _ one found
        have := List.sizeOf_lt_of_mem member
        subst is
        simp at this ⊢
        omega
      | «TRecordValue» spread values names =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        obtain ⟨_, v, two, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        obtain ⟨a, first, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨b, second, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨A, B, rfl, rfl, from_⟩ := andThen_is _ _ _ found
        refine post_then (?_ : Post (H.view s) (H.view u) A) (expr_fields H walk values (fun x member n e is => sub e (by
          have := List.sizeOf_lt_of_mem member
          subst is
          simp at this ⊢
          omega)) 0 _ _ _ two second) from_
        rw [«linear».«option».eq_def] at one
        unfold «claims».«ifThere» at first
        cases spread with
        | none =>
          simp only [bind_pure, pure_bind, pure_ok] at first
          cases first
          simp only [pure_run] at one
          cases one
          exact post_nothing _
        | some given =>
          simp only [bind_pure, pure_bind] at one first
          obtain ⟨_, w, walked, one⟩ := then_ok one
          rw [pure_run] at one
          cases one
          exact sub given (by simp; omega) _ _ _ _ walked first
      | «TChoose» condition yes no =>
        try simp only at run found
        obtain ⟨_, u, one, run⟩ := then_ok run
        obtain ⟨_, v, two, run⟩ := then_ok run
        rw [pure_run] at run
        cases run
        obtain ⟨a, first, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨b, second, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨c, third, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨either, joining, found⟩ := (bind_ok _ _ _).mp found
        obtain ⟨A, B, rfl, rfl, from_⟩ := andThen_is _ _ _ found
        unfold «claims».«oneOf» at joining
        cases b with
        | none => simp [pure_ok] at joining
        | some Y =>
          cases c with
          | none => simp [pure_ok] at joining
          | some N =>
            simp only [bind_pure, pure_bind, pure_ok] at joining
            cases joining
            refine post_then (sub condition (by simp; omega) _ _ _ _ one first) ?_ from_
            rw [«linear».«either».eq_def] at two
            obtain ⟨before, s1, asked, two⟩ := then_ok two
            rw [H.names] at asked
            cases asked
            simp only [pure_bind] at two
            obtain ⟨_, s2, yes_, two⟩ := then_ok two
            obtain ⟨after, s3, asked, two⟩ := then_ok two
            rw [H.names] at asked
            cases asked
            try simp only [pure_bind] at two
            obtain ⟨_, s4, set, two⟩ := then_ok two
            obtain ⟨t', put, seen⟩ := H.setNames (H.view u) s2
            rw [put] at set
            cases set
            obtain ⟨_, s5, no_, two⟩ := then_ok two
            obtain ⟨last, s6, asked, two⟩ := then_ok two
            rw [H.names] at asked
            cases asked
            obtain ⟨joined, s7, merged, two⟩ := then_ok two
            have keep := lift_state merged
            subst keep
            have merged := lift_eq merged
            obtain ⟨again, s8, merged', two⟩ := then_ok two
            have keep := lift_state merged'
            subst keep
            have merged' := lift_eq merged'
            rw [merged] at merged'
            cases merged'
            obtain ⟨_, s9, set, two⟩ := then_ok two
            obtain ⟨t'', put', seen'⟩ := H.setNames («record bound spent».mk (H.view u).«bound» joined) _
            rw [put'] at set
            cases set
            rw [pure_run] at two
            cases two
            have left := sub yes (by simp; omega) _ _ _ _ yes_ second
            have right := sub no (by simp; omega) _ _ _ _ no_ third
            rw [seen] at right
            have has := both_has _ _ _ merged
            refine post_either left right (by rw [seen']) (fun n h => ?_) (fun n h => ?_)
            · rw [seen']; exact has.1 n h
            · rw [seen']; exact has.2 n h
      | _ => simp [pure_ok] at found

/-! From the whole check down to the one expression. -/

abbrev Ran := Unit × Unit
abbrev Raised := Empty ⊕ ((Text × (Int × (Text × Unit))) ⊕ Empty)
abbrev Done := Map Text Bool
abbrev Noted := («record body id kind line operation params walk» «typed».«TBody» Trellis.Text Trellis.Text Int Int (List Trellis.Text) («record definitions linear onceUnions path world» (Trellis.Map Trellis.Text («record body params» «typed».«TBody» (List Trellis.Text))) (Trellis.Map Trellis.Text Bool) (Trellis.Map Trellis.Text Bool) Trellis.Text («record cases effects kinds order scopes types values» (Trellis.Map Trellis.Text (List («record fields index name union» (List «shapes».«Type») Int Trellis.Text Trellis.Text))) (Trellis.Map Trellis.Text («record id isExternal name operations params» Trellis.Text Bool Trellis.Text (List («record index kind name params result typeParams» Int Trellis.Text Trellis.Text (List «shapes».«Type») «shapes».«Type» (List Trellis.Text))) (List Trellis.Text))) (Trellis.Map Trellis.Text (List Bool)) (List Trellis.Text) (Trellis.Map Trellis.Text («record exported home isTrusted line own ownEffects ownTypes ownValues path visible» («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)) Trellis.Text Bool Int («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)) (List Trellis.Text) (List Trellis.Text) (List Trellis.Text) Trellis.Text («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)))) (Trellis.Map Trellis.Text («record body home id line name params» «syntax».«TypeBody» Trellis.Text Trellis.Text Int Trellis.Text (List Trellis.Text))) (Trellis.Map Trellis.Text («record annotation effectParams home id isFunction line name typeParams value valueLine» (Option «shapes».«Type») (List Trellis.Text) Trellis.Text Trellis.Text Bool Int Trellis.Text (List Trellis.Text) «syntax».«Expr» Int)))))
abbrev Given := («record at id line operation path» Int Trellis.Text Int Int Trellis.Text)
abbrev Inner := Ran × (Names × (Done × (List Noted × (List Given × Unit))))

/-- The handlers the claim gives. -/
def unfilled : «types».«Types».Ops Ran Raised :=
  { «newVar» := (fun _ => do return (0 : Int)), «variables» := (fun _ => do return (0 : Int)),
    «variable» := (fun _ => do return («record allowed bound».mk ([] : List Text) (none : Option «shapes».«Type»))),
    «setVariable» := (fun _ _ => do return ()), «newMeta» := (fun _ => do return (0 : Int)),
    «meta» := (fun _ => do return []), «setMeta» := (fun _ _ => do return ()), «metaGiven» := (fun _ => do return []), «setMetaGiven» := (fun _ _ => do return ()) }

def refusing : «world».«Abort».Ops Ran Raised :=
  { «abort» := fun path line message => throw (Why.raised (Sum.inr (Sum.inl (path, line, message, ())))) }

/-- The names a `try` of the check keeps, as `checkOnce` handles `Flow`. -/
def keeping : Handlers Inner (Raised ⊕ Empty) where
  flow :=
    { «names» := (fun _ => do pure (← Trellis.read (fun l => l.1))),
      «setNames» := (fun names_ => do
        let v := names_
        Trellis.write (fun l => (v, l.2))
        return ()),
      «seen» := (fun key_ => do pure (← «linear».«marked» (Map.get (← Trellis.read (fun l => l.2.1)) key_))),
      «see» := (fun key_ => do
        let v := (Map.set (← Trellis.read (fun l => l.2.1)) key_ true)
        Trellis.write (fun l => (l.1, (v, l.2.2)))
        return ()),
      «handled» := (fun clause_ => do
        let v := (← Trellis.read (fun l => l.2.2.1)) ++ [clause_]
        Trellis.write (fun l => (l.1, (l.2.1, (v, l.2.2.2))))
        return ()),
      «given» := (fun one_ => do
        let v := (← Trellis.read (fun l => l.2.2.2.1)) ++ [one_]
        Trellis.write (fun l => (l.1, (l.2.1, (l.2.2.1, (v, l.2.2.2.2)))))
        return ()),
      «clauses» := (fun _ => do pure (← Trellis.read (fun l => l.2.2.1))),
      «givens» := (fun _ => do pure (← Trellis.read (fun l => l.2.2.2.1))) }
  types := unfilled.via Trellis.widen
  abort := refusing.via Trellis.widen
  view := fun s => s.2.1
  names := fun _ => rfl
  setNames := fun n s => ⟨(s.1, (n, s.2.2)), rfl, rfl⟩
  seen := fun k s b t h => by
    have : («linear».«marked» (Map.get s.2.2.1 k) : M Bool) = pure ((Map.get s.2.2.1 k).getD false) := by
      unfold «linear».«marked»; cases Map.get s.2.2.1 k <;> rfl
    change (do let v ← (liftM («linear».«marked» (Map.get s.2.2.1 k) : M Bool) : E Inner (Raised ⊕ Empty) Bool); pure v) s = _ at h
    simp only [this, lifted_pure, pure_bind] at h
    cases h; rfl
  see := fun _ _ _ h => by cases h; rfl
  handled := fun _ _ _ h => by cases h; rfl
  given := fun _ _ _ h => by cases h; rfl
  unfilled := fun _ => by funext s; rfl
  aborts := fun _ _ _ _ _ _ h => by cases h

theorem handling_ok {σ ε L α : Type} (init : L) (body : E (σ × L) (ε ⊕ Empty) α)
    (final : Empty → E (σ × L) ε α) (s t : σ) (v : α)
    (run : (Trellis.handling init body final : E σ ε α) s = some (.ok v, t)) :
    ∃ u, body (s, init) = some (.ok v, u) := by
  unfold Trellis.handling at run
  simp only [ExceptT.run, ExceptT.mk] at run
  cases went : body (s, init) with
  | none => rw [went] at run; cases run
  | some q =>
    obtain ⟨r, u⟩ := q
    rw [went] at run
    cases r with
    | ok w => cases run; exact ⟨u, rfl⟩
    | error why =>
      cases why with
      | stop why => cases run
      | raised what =>
        rcases what with what | impossible
        · cases run
        · exact impossible.elim

theorem bindAll_bound (H : Handlers σ ε) (params : List Text) : ∀ (n : Nat) (s t : σ),
    («linear».«bindAll» H.flow params n : E σ ε Unit) s = some (.ok (), t) →
    ∀ x, Bound (H.view t) x → Bound (H.view s) x ∨ x ∈ params := by
  intro n
  induction k : params.length - n generalizing n with
  | zero =>
    intro s t run x h
    have high : (n : Int) ≥ Trellis.length params := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«bindAll».eq_def] at run
    simp [high, pure_run] at run
    subst run
    exact .inl h
  | succ k more =>
    intro s t run x h
    have small : n < params.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length params := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«bindAll».eq_def] at run
    simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of params n _ (List.getElem?_eq_getElem small), lifted_value] at run
    obtain ⟨_, s1, one, run⟩ := then_ok run
    obtain ⟨n', s2, add, run⟩ := then_ok run
    obtain ⟨_, s3, rest, run⟩ := then_ok run
    rw [pure_run] at run
    cases run
    have keep := lift_state add
    subst keep
    have := add_ok _ _ _ (lift_eq add)
    have : n' = ((n + 1 : Nat) : Int) := by omega
    subst this
    rcases more (n + 1) (by omega) _ _ rest x h with before | among
    · unfold «linear».«bind» at one
      obtain ⟨names, u, asked, one⟩ := then_ok one
      rw [H.names] at asked
      cases asked
      simp only [pure_bind] at one
      obtain ⟨_, v, set, one⟩ := then_ok one
      obtain ⟨t', put, seen⟩ := H.setNames («record bound spent».mk ((H.view s).«bound».set params[n] true)
        ((H.view s).«spent».remove params[n])) s
      rw [put] at set
      cases set
      rw [pure_run] at one
      cases one
      rw [seen] at before
      by_cases same : x = params[n]
      · exact .inr (same ▸ List.getElem_mem small)
      · left
        unfold Bound at before ⊢
        simpa [Map.get_set_other _ _ _ _ same] using before
    · exact .inr among

theorem comesAgain_no (reads : List Text) (name : Text) : ∀ (n : Nat), name ∉ reads.drop n → ∀ b,
    «claims».«comesAgain» reads name n = some (.ok b) → b = false := by
  intro n
  induction k : reads.length - n generalizing n with
  | zero =>
    intro _ b run
    have high : (n : Int) ≥ Trellis.length reads := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«comesAgain».eq_def] at run
    simp [high, pure_ok] at run
    exact run
  | succ k more =>
    intro absent b run
    have small : n < reads.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length reads := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [List.drop_eq_getElem_cons small, List.mem_cons, not_or] at absent
    have differ : (reads[n] == name) = false := by simpa using Ne.symm absent.1
    rw [«claims».«comesAgain».eq_def] at run
    simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of reads n _ (List.getElem?_eq_getElem small), ok_bind, differ] at run
    obtain ⟨n', add, run⟩ := (bind_ok _ _ _).mp run
    have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
    subst this
    exact more (n + 1) (by omega) absent.2 b run

theorem index_ok {α : Type} (list : List α) (at' : Int) (v : α) (h : Trellis.index list at' = some (.ok v)) :
    0 ≤ at' ∧ list[at'.toNat]? = some v := by
  unfold Trellis.index at h
  split at h
  · exact absurd h nofun
  · split at h
    · rw [pure_ok] at h; subst h; exact ⟨by omega, ‹_›⟩
    · exact absurd h nofun

theorem readsEachOnce_yes (reads params : List Text) (once : reads.Nodup) (among : ∀ x ∈ reads, x ∈ params) :
    ∀ (n : Nat) (b : Bool), «claims».«readsEachOnce» reads params n = some (.ok b) → b = true := by
  intro n
  induction k : reads.length - n generalizing n with
  | zero =>
    intro b run
    have high : (n : Int) ≥ Trellis.length reads := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«claims».«readsEachOnce».eq_def] at run
    simp [high, pure_ok] at run
    exact run
  | succ k more =>
    intro b run
    have small : n < reads.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length reads := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have fresh : reads[n] ∉ reads.drop (n + 1) := by
      have := once.sublist (List.drop_sublist n reads)
      rw [List.drop_eq_getElem_cons small, List.nodup_cons] at this
      exact this.1
    have here : List.contains params reads[n] = true :=
      List.contains_iff_mem.mpr (among _ (List.getElem_mem small))
    rw [«claims».«readsEachOnce».eq_def] at run
    simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure] at run
    have entry : ∀ v, Trellis.index reads (n : Int) = some (.ok v) → v = reads[n] := by
      intro v h
      have := (index_ok _ _ _ h).2
      simp [List.getElem?_eq_getElem small] at this
      exact this.symm
    obtain ⟨x, one, run⟩ := (bind_ok _ _ _).mp run
    cases entry x one
    rw [here] at run
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at run
    obtain ⟨y, two, run⟩ := (bind_ok _ _ _).mp run
    cases entry y two
    obtain ⟨next, add, run⟩ := (bind_ok _ _ _).mp run
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
    subst this
    obtain ⟨again, asked, run⟩ := (bind_ok _ _ _).mp run
    have := comesAgain_no reads _ (n + 1) fresh again asked
    subst this
    simp only [Bool.false_eq_true, if_false] at run
    obtain ⟨next', add', run⟩ := (bind_ok _ _ _).mp run
    have : next' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add'; omega
    subst this
    exact more (n + 1) (by omega) b run

/-- Where the claim's run of the check accepts, so does the walk of the
expression, from names that are all parameters. -/
theorem accepted_reads (world : _) (params : List Text) (value : TE) (P : Paths)
    (ran : «claims».«accepted» world params value = some (.ok true))
    (found : «claims».«paths» value = some (.ok (some P))) :
    ∀ p ∈ P, p.Nodup ∧ ∀ x ∈ p, x ∈ params := by
  unfold «claims».«accepted» Trellis.run Trellis.handling at ran
  simp only [pure_bind] at ran
  cases went : («linear».«checkOnce» unfilled refusing world
      (Map.set Map.empty (text "f") («record body params».mk (.«TExprBody» value) params)) : E Ran Raised Unit) ((), ()) with
  | none =>
    simp only [unfilled, refusing] at went
    simp only [ExceptT.run, ExceptT.mk, bind_run, went] at ran
    cases ran
  | some q =>
    obtain ⟨r, t⟩ := q
    cases r with
    | error why =>
      simp only [unfilled, refusing] at went
      simp only [ExceptT.run, ExceptT.mk, bind_run, went, Option.bind_some] at ran
      cases why with
      | stop why => cases ran
      | raised what =>
        rcases what with impossible | what | impossible
        · exact impossible.elim
        · cases ran
        · exact impossible.elim
    | ok u =>
      unfold «linear».«checkOnce» at went
      simp only [bind_pure, pure_bind] at went
      obtain ⟨unions, s1, _, went⟩ := then_ok went
      have handled := went
      obtain ⟨u2, body⟩ := handling_ok _ _ _ _ _ _ handled
      try simp only [pure_bind, bind_pure] at body
      obtain ⟨_, u3, each, _⟩ := then_ok body
      have only : (Map.set (Map.empty : Map Text («record body params» «typed».«TBody» (List Text))) (text "f")
          («record body params».mk (.«TExprBody» value) params)).keys = [text "f"] := rfl
      rw [only, «linear».«each».eq_def] at each
      have first : ¬ ((0 : Int) ≥ Trellis.length [text "f"]) := by decide
      have at0 : Trellis.index [text "f"] (0 : Int) = some (.ok (text "f")) := rfl
      simp only [first, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure, at0, lifted_value] at each
      obtain ⟨_, u4, one, _⟩ := then_ok each
      rw [«linear».«walkDefinition».eq_def] at one
      simp only [bind_pure, pure_bind] at one
      obtain ⟨info, u5, _, one⟩ := then_ok one
      obtain ⟨path, u6, _, one⟩ := then_ok one
      simp only [Map.get_set_self, pure_bind, bind_pure] at one
      obtain ⟨_, u7, inside, _⟩ := then_ok one
      rw [«linear».«function».eq_def] at inside
      obtain ⟨outer, v1, _, inside⟩ := then_ok inside
      simp only [pure_bind] at inside
      obtain ⟨_, v2, fresh, inside⟩ := then_ok inside
      obtain ⟨_, v3, binding, inside⟩ := then_ok inside
      obtain ⟨_, v4, walking, _⟩ := then_ok inside
      obtain ⟨t', put, seen⟩ := keeping.setNames («record bound spent».mk Map.empty Map.empty) v1
      have same : some (Except.ok (), t') = some (Except.ok (), v2) := put.symm.trans fresh
      cases same
      rw [«linear».«walkBody».eq_def] at walking
      simp only [bind_pure, pure_bind] at walking
      obtain ⟨_, v5, walked, rest⟩ := then_ok walking
      rw [pure_run] at rest
      cases rest
      have post := walks keeping value _ _ _ P walked found
      have bound := bindAll_bound keeping params 0 _ _ binding
      intro p hp
      refine ⟨(post.2.2 p hp).1, fun x hx => ?_⟩
      have := ((post.2.2 p hp).2 x hx).1
      rcases bound x this with before | among
      · rw [seen] at before
        simp [Bound, Map.get_empty] at before
      · exact among

/-! ## Statements, `if` and `match`

A run goes along with the walk: whatever it has read, the walk has marked. -/

abbrev W := («record definitions linear onceUnions path world» (Trellis.Map Trellis.Text («record body params» «typed».«TBody» (List Trellis.Text))) (Trellis.Map Trellis.Text Bool) (Trellis.Map Trellis.Text Bool) Trellis.Text («record cases effects kinds order scopes types values» (Trellis.Map Trellis.Text (List («record fields index name union» (List «shapes».«Type») Int Trellis.Text Trellis.Text))) (Trellis.Map Trellis.Text («record id isExternal name operations params» Trellis.Text Bool Trellis.Text (List («record index kind name params result typeParams» Int Trellis.Text Trellis.Text (List «shapes».«Type») «shapes».«Type» (List Trellis.Text))) (List Trellis.Text))) (Trellis.Map Trellis.Text (List Bool)) (List Trellis.Text) (Trellis.Map Trellis.Text («record exported home isTrusted line own ownEffects ownTypes ownValues path visible» («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)) Trellis.Text Bool Int («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)) (List Trellis.Text) (List Trellis.Text) (List Trellis.Text) Trellis.Text («record cases effects types values» (Trellis.Map Trellis.Text («record name union» Trellis.Text Trellis.Text)) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text) (Trellis.Map Trellis.Text Trellis.Text)))) (Trellis.Map Trellis.Text («record body home id line name params» «syntax».«TypeBody» Trellis.Text Trellis.Text Int Trellis.Text (List Trellis.Text))) (Trellis.Map Trellis.Text («record annotation effectParams home id isFunction line name typeParams value valueLine» (Option «shapes».«Type») (List Trellis.Text) Trellis.Text Trellis.Text Bool Int Trellis.Text (List Trellis.Text) «syntax».«Expr» Int))))
abbrev End := «claims».«End»
abbrev Run := «record at end» Int «claims».«End»
abbrev TS := «typed».«TStmt»
abbrev TB := «typed».«TBody»

/-- Every name the walk would let through is one the run may still read. -/
def Held (S : List Text) (N : Names) : Prop := ∀ x, Bound N x → ¬ Spent N x → x ∈ S

def Grows (N M : Names) : Prop := ∀ x, Bound N x → Bound M x

/-- How a run ends, against the walk's names before and after. -/
def Fine (e : End) (N M : Names) : Prop := e ≠ .«Barred» ∧ ∀ S, e = .«Goes» S → Held S M ∧ Grows N M

theorem grows_refl (N : Names) : Grows N N := fun _ h => h

theorem fine_goes {S : List Text} {N M : Names} (h : Held S M) (g : Grows N M) : Fine (.«Goes» S) N M :=
  ⟨(fun x => by cases x), fun _ x => by cases x; exact ⟨h, g⟩⟩
theorem fine_left (N M : Names) : Fine .«Left» N M := ⟨(fun x => by cases x), (fun _ x => by cases x)⟩
theorem fine_stopped (N M : Names) : Fine .«Stopped» N M := ⟨(fun x => by cases x), (fun _ x => by cases x)⟩

/-- Where a run does not go on, the walk's states do not matter. -/
theorem fine_stuck {e : End} {A B N M : Names} (h : Fine e A B) (stuck : ∀ S, e ≠ .«Goes» S) : Fine e N M :=
  ⟨h.1, fun S x => absurd x (stuck S)⟩

theorem fine_after {e : End} {A B C : Names} (g : Grows A B) (h : Fine e B C) : Fine e A C :=
  ⟨h.1, fun S x => ⟨(h.2 S x).1, fun n hn => (h.2 S x).2 n (g n hn)⟩⟩

theorem fine_spent {e : End} {A : Names} {b m1 m2 : Map Text Bool}
    (h : Fine e A («record bound spent».mk b m1))
    (more : ∀ n, (m1.get n).getD false = true → (m2.get n).getD false = true) :
    Fine e A («record bound spent».mk b m2) :=
  ⟨h.1, fun S x => ⟨fun n bn ns => (h.2 S x).1 n bn (fun a => ns (more n a)), (h.2 S x).2⟩⟩

/-- A side of a branch, against what the walk makes of both. -/
theorem fine_merge {e : End} {A M : Names} {made : Map Text Bool} (h : Fine e A M)
    (more : ∀ n, Spent M n → (made.get n).getD false = true) : Fine e A («record bound spent».mk A.«bound» made) :=
  ⟨h.1, fun S x => ⟨fun n bn ns => (h.2 S x).1 n ((h.2 S x).2 n bn) (fun a => ns (more n a)), fun _ hn => hn⟩⟩

theorem filter_is (S : List Text) (name : Text) :
    Trellis.filter (m := M) S (fun other => pure (other != name)) = pure (S.filter (fun other => other != name)) := by
  unfold Trellis.filter List.filterM
  have aux : ∀ (rest done : List Text), List.filterAuxM (m := M) (fun other => pure (other != name)) rest done =
      pure ((rest.filter (fun other => other != name)).reverse ++ done) := by
    intro rest
    induction rest with
    | nil => intro done; rfl
    | cons x more ih =>
      intro done
      rw [List.filterAuxM, pure_bind, ih, List.filter_cons]
      cases (x != name) <;> simp
  rw [aux, pure_bind, List.append_nil, List.reverse_reverse]

theorem used (walk : W) (line : Int) (name : Text) (s t : σ)
    (run : («linear».«use» H.flow H.abort walk line name : E σ ε Unit) s = some (.ok (), t))
    (S : List Text) (k : Int) (r : Run) (read : «claims».«read» name S k = some (.ok r))
    (inv : Held S (H.view s)) : Fine r.«end» (H.view s) (H.view t) := by
  have post := use_post H walk line name s t run
  have one := post.2.2 [name] (by simp)
  have here := one.2 name (by simp)
  have mine : name ∈ S := inv name here.1 here.2.1
  have yes : List.contains S name = true := List.contains_iff_mem.mpr mine
  unfold «claims».«read» at read
  simp only [yes, Bool.not_true, Bool.false_eq_true, if_false, pure_bind, bind_pure, filter_is, pure_ok,
    Except.ok.injEq] at read
  subst read
  have same : (H.view t).«bound» = (H.view s).«bound» := post.1
  refine fine_goes (fun x bx ns => ?_) (fun x bx => by unfold Bound at bx ⊢; rw [same]; exact bx)
  have bs : Bound (H.view s) x := by unfold Bound at bx ⊢; rw [same] at bx; exact bx
  have old := inv x bs (fun a => ns (post.2.1 x a))
  rw [List.mem_filter]
  refine ⟨old, ?_⟩
  have differ : x ≠ name := fun h => ns (h ▸ here.2.2)
  simpa using differ

theorem bound_anew (name : Text) (s t : σ)
    (run : («linear».«bind» H.flow name : E σ ε Unit) s = some (.ok (), t))
    (S S' : List Text) (held : «claims».«hold» S name = some (.ok S'))
    (inv : Held S (H.view s)) : Held S' (H.view t) ∧ Grows (H.view s) (H.view t) := by
  unfold «linear».«bind» at run
  obtain ⟨names, s1, asked, run⟩ := then_ok run
  rw [H.names] at asked
  cases asked
  simp only [pure_bind] at run
  obtain ⟨_, s2, set, run⟩ := then_ok run
  obtain ⟨t', put, seen⟩ := H.setNames («record bound spent».mk ((H.view s).«bound».set name true)
    ((H.view s).«spent».remove name)) s
  rw [put] at set
  cases set
  obtain ⟨_, rfl⟩ := pure_state run
  unfold «claims».«hold» at held
  simp only [pure_ok, Except.ok.injEq, List.singleton_append] at held
  subst held
  constructor
  · intro x bx ns
    by_cases same : x = name
    · subst same; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (inv x ?_ (fun a => ns ?_))
      · unfold Bound at bx ⊢
        rw [seen] at bx
        simpa [Map.get_set_other _ _ _ _ same] using bx
      · unfold Spent at a ⊢
        rw [seen]
        simpa [Map.get_remove_other _ _ _ same] using a
  · intro x bx
    unfold Bound at bx ⊢
    rw [seen]
    by_cases same : x = name
    · subst same; simp [Map.get_set_self]
    · simpa [Map.get_set_other _ _ _ _ same] using bx

theorem matched_all (walk : W) (parts : List «typed».«TPattern»)
    (each : ∀ p ∈ parts, ∀ (s t : σ) (S S' : List Text),
      («linear».«bindPattern» H.flow p : E σ ε Unit) s = some (.ok (), t) →
      «claims».«matched» p S = some (.ok S') → Held S (H.view s) → Held S' (H.view t) ∧ Grows (H.view s) (H.view t)) :
    ∀ (n : Nat) (s t : σ) (S S' : List Text),
      («linear».«bindPatterns» H.flow parts n : E σ ε Unit) s = some (.ok (), t) →
      «claims».«matchedAll» parts n S = some (.ok S') → Held S (H.view s) → Held S' (H.view t) ∧ Grows (H.view s) (H.view t) := by
  intro n
  induction k : parts.length - n generalizing n with
  | zero =>
    intro s t S S' run went inv
    have high : (n : Int) ≥ Trellis.length parts := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«bindPatterns».eq_def] at run
    rw [«claims».«matchedAll».eq_def] at went
    simp [high, pure_run] at run
    simp [high, pure_ok] at went
    subst run went
    exact ⟨inv, grows_refl _⟩
  | succ k more =>
    intro s t S S' run went inv
    have small : n < parts.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length parts := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«bindPatterns».eq_def] at run
    rw [«claims».«matchedAll».eq_def] at went
    simp only [low, high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of parts n _ (List.getElem?_eq_getElem small), lifted_value] at run
    simp only [low, high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure,
      index_of parts n _ (List.getElem?_eq_getElem small), ok_bind] at went
    obtain ⟨_, s1, one, run⟩ := then_ok run
    obtain ⟨n', s2, add, run⟩ := then_ok run
    obtain ⟨_, s3, rest, run⟩ := then_ok run
    obtain ⟨_, rfl⟩ := pure_state run
    have keep := lift_state add
    subst keep
    have := add_ok _ _ _ (lift_eq add)
    have : n' = ((n + 1 : Nat) : Int) := by omega
    subst this
    obtain ⟨next, add', went⟩ := (bind_ok _ _ _).mp went
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add'; omega
    subst this
    obtain ⟨S1, first, went⟩ := (bind_ok _ _ _).mp went
    have part := each _ (List.getElem_mem small) _ _ _ _ one first inv
    have after := more (n + 1) (by omega) _ _ _ _ rest went part.1
    exact ⟨after.1, fun x h => after.2 x (part.2 x h)⟩

theorem matched_one (walk : W) (p : «typed».«TPattern») : ∀ (s t : σ) (S S' : List Text),
    («linear».«bindPattern» H.flow p : E σ ε Unit) s = some (.ok (), t) →
    «claims».«matched» p S = some (.ok S') → Held S (H.view s) → Held S' (H.view t) ∧ Grows (H.view s) (H.view t) := by
  induction h : sizeOf p using Nat.strongRecOn generalizing p with
  | _ size ih =>
    subst h
    intro s t S S' run went inv
    have sub : ∀ q : «typed».«TPattern», sizeOf q < sizeOf p → ∀ (s t : σ) (S S' : List Text),
        («linear».«bindPattern» H.flow q : E σ ε Unit) s = some (.ok (), t) →
        «claims».«matched» q S = some (.ok S') → Held S (H.view s) → Held S' (H.view t) ∧ Grows (H.view s) (H.view t) :=
      fun q small => ih _ small q rfl
    rw [«linear».«bindPattern».eq_def] at run
    rw [«claims».«matched».eq_def] at went
    cases p with
    | «TPName» name kind =>
      simp only [bind_pure, pure_bind] at run went
      obtain ⟨_, s1, one, run⟩ := then_ok run
      obtain ⟨_, rfl⟩ := pure_state run
      exact bound_anew H name _ _ one S S' went inv
    | «TPCons» a head tail =>
      simp only [bind_pure, pure_bind] at run went
      obtain ⟨_, s1, one, run⟩ := then_ok run
      obtain ⟨_, s2, two, run⟩ := then_ok run
      obtain ⟨_, rfl⟩ := pure_state run
      obtain ⟨S1, first, went⟩ := (bind_ok _ _ _).mp went
      have part := sub head (by simp; omega) _ _ _ _ one first inv
      have after := sub tail (by simp; omega) _ _ _ _ two went part.1
      exact ⟨after.1, fun x h => after.2 x (part.2 x h)⟩
    | «TPCase» a b parts =>
      simp only [bind_pure, pure_bind] at run went
      obtain ⟨_, s1, all, run⟩ := then_ok run
      obtain ⟨_, rfl⟩ := pure_state run
      exact matched_all H walk parts (fun q hq => sub q (by
        have := List.sizeOf_lt_of_mem hq; simp; omega)) 0 _ _ _ _ all went inv
    | «TPAny» =>
      simp only [bind_pure, pure_bind, pure_run] at run
      simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at went
      cases run; subst went; exact ⟨inv, grows_refl _⟩
    | «TPNil» =>
      simp only [bind_pure, pure_bind, pure_run] at run
      simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at went
      cases run; subst went; exact ⟨inv, grows_refl _⟩

/-! A run does not go on past a `try`. -/

theorem leaving_leaves (o r : Run) (h : «claims».«leaving» o = some (.ok r)) : ∀ S, r.«end» ≠ .«Goes» S := by
  intro S goes
  obtain ⟨at', e⟩ := o
  unfold «claims».«leaving» at h
  cases e <;> simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at h <;> subst h <;> cases goes

theorem try_leaves (tried : «typed».«TBlock») (clauses : List «typed».«TClause») (S ch : List _) (k : Int) (r : Run)
    (run : «claims».«runTry» tried clauses S ch k = some (.ok r)) : ∀ S', r.«end» ≠ .«Goes» S' := by
  rw [«claims».«runTry».eq_def] at run
  obtain ⟨c, _, run⟩ := (bind_ok _ _ _).mp run
  simp only [pure_bind] at run
  repeat' (first
    | exact leaving_leaves _ _ run
    | (obtain ⟨_, _, run⟩ := (bind_ok _ _ _).mp run)
    | (simp only [pure_bind] at run)
    | split at run)
  all_goals
    simp only [pure_ok, Except.ok.injEq] at run
    subst run
    intro S' goes
    simp_all

/-! A run that goes on past an `if` came by a side the walk does not leave out. -/

theorem block_falls (code : «typed».«TBlock») (S S' ch : List _) (k : Int) (r : Run)
    (run : «claims».«runBlock» code S ch k = some (.ok r)) (goes : r.«end» = .«Goes» S') :
    «linear».«returns» code = some (.ok false) := by
  obtain ⟨line, statements, returns⟩ := code
  rw [«claims».«runBlock».eq_def] at run
  simp only [bind_pure, pure_bind] at run
  obtain ⟨one, _, run⟩ := (bind_ok _ _ _).mp run
  cases returns
  · rfl
  · cases e : one.«end» <;> rw [e] at run <;>
      simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq, if_true] at run <;> subst run <;>
      first | cases goes | (rw [e] at goes; cases goes)

theorem stmt_falls (one : TS) : ∀ (S S' : List Text) (ch : List Int) (k : Int) (r : Run),
    «claims».«runStatement» one S ch k = some (.ok r) → r.«end» = .«Goes» S' →
    «linear».«ifReturns» one = some (.ok false) := by
  induction h : sizeOf one using Nat.strongRecOn generalizing one with
  | _ size ih =>
    subst h
    intro S S' ch k r run goes
    rw [«claims».«runStatement».eq_def] at run
    rw [«linear».«ifReturns».eq_def]
    cases one with
    | «TLet» _ _ _ _ _ => rfl
    | «TExprStmt» _ _ => rfl
    | «TTry» _ tried clauses _ =>
      simp only [bind_pure, pure_bind] at run
      exact absurd goes (try_leaves tried clauses _ _ _ _ run S')
    | «TReturn» l value =>
      simp only [bind_pure, pure_bind] at run
      obtain ⟨o, _, run⟩ := (bind_ok _ _ _).mp run
      cases e : o.«end» <;> rw [e] at run <;>
        simp only [pure_ok, Except.ok.injEq] at run <;> subst run <;>
        first | cases goes | (rw [e] at goes; cases goes)
    | «TIf» l condition yes otherwise =>
      simp only [bind_pure, pure_bind] at run ⊢
      obtain ⟨o, _, run⟩ := (bind_ok _ _ _).mp run
      cases e : o.«end» with
      | «Goes» now =>
        rw [e] at run; simp only [bind_pure, pure_bind] at run
        obtain ⟨chosen, _, run⟩ := (bind_ok _ _ _).mp run
        split at run
        · obtain ⟨next, _, run⟩ := (bind_ok _ _ _).mp run
          rw [block_falls yes now S' ch next r run goes]
          rfl
        · obtain ⟨next, _, run⟩ := (bind_ok _ _ _).mp run
          have other : «linear».«elseReturns» otherwise = some (.ok false) := by
            rw [«claims».«runElse».eq_def] at run
            rw [«linear».«elseReturns».eq_def]
            cases otherwise with
            | «TNoElse» => rfl
            | «TElseIf» nested =>
              simp only [bind_pure, pure_bind] at run ⊢
              exact ih (sizeOf nested) (by simp; omega) nested rfl _ _ _ _ _ run goes
            | «TElseBlock» code =>
              simp only [bind_pure, pure_bind] at run ⊢
              exact block_falls code _ _ _ _ _ run goes
          rw [other]
          cases h : «linear».«returns» yes with
          | none => obtain ⟨l2, st2, rt⟩ := yes; rw [«linear».«returns».eq_def] at h; cases h
          | some x =>
            obtain ⟨l2, st2, rt⟩ := yes
            rw [«linear».«returns».eq_def] at h
            cases h
            cases rt <;> rfl
      | «Left» =>
        rw [e] at run; simp only [pure_ok, Except.ok.injEq] at run; subst run; rw [e] at goes; cases goes
      | «Stopped» =>
        rw [e] at run; simp only [pure_ok, Except.ok.injEq] at run; subst run; rw [e] at goes; cases goes
      | «Barred» =>
        rw [e] at run; simp only [pure_ok, Except.ok.injEq] at run; subst run; rw [e] at goes; cases goes

theorem else_falls (otherwise : «typed».«TElse») (S S' : List Text) (ch : List Int) (k : Int) (r : Run)
    (run : «claims».«runElse» otherwise S ch k = some (.ok r)) (goes : r.«end» = .«Goes» S') :
    «linear».«elseReturns» otherwise = some (.ok false) := by
  rw [«claims».«runElse».eq_def] at run
  rw [«linear».«elseReturns».eq_def]
  cases otherwise with
  | «TNoElse» => rfl
  | «TElseIf» nested =>
    simp only [bind_pure, pure_bind] at run ⊢
    exact stmt_falls nested _ _ _ _ _ run goes
  | «TElseBlock» code =>
    simp only [bind_pure, pure_bind] at run ⊢
    exact block_falls code _ _ _ _ _ run goes

def fieldValue : «typed».«TFieldValue» → TE
  | .«TFieldValue» _ v => v

def itemValue : «typed».«TItem» → TE
  | .«TItem» _ v => v

/-! What each part of a body has to satisfy. -/

abbrev ExprFine (H : Handlers σ ε) (x : TE) : Prop :=
  ∀ (walk : W) (s t : σ) (S : List Text) (ch : List Int) (k : Int) (r : Run),
    («linear».«expr» H.flow H.types H.abort walk x : E σ ε Unit) s = some (.ok (), t) →
    «claims».«runExpr» x S ch k = some (.ok r) → Held S (H.view s) → Fine r.«end» (H.view s) (H.view t)

abbrev BodyFine (H : Handlers σ ε) (x : TB) : Prop :=
  ∀ (walk : W) (s t : σ) (S : List Text) (ch : List Int) (k : Int) (r : Run),
    («linear».«walkBody» H.flow H.types H.abort walk x : E σ ε Unit) s = some (.ok (), t) →
    «claims».«runBody» x S ch k = some (.ok r) → Held S (H.view s) → Fine r.«end» (H.view s) (H.view t)

/-- The expressions are walked one after another. -/
inductive Walked (H : Handlers σ ε) (walk : W) : List TE → σ → σ → Prop where
  | nil (s : σ) : Walked H walk [] s s
  | cons {x : TE} {xs : List TE} {s u t : σ} (one : («linear».«expr» H.flow H.types H.abort walk x : E σ ε Unit) s = some (.ok (), u))
      (rest : Walked H walk xs u t) : Walked H walk (x :: xs) s t

theorem all_fine (walk : W) (values : List TE) (each : ∀ x ∈ values, ExprFine H x) :
    ∀ (n : Nat) (s t : σ) (S : List Text) (ch : List Int) (k : Int) (r : Run),
      Walked H walk (values.drop n) s t → «claims».«runAll» values n S ch k = some (.ok r) →
      Held S (H.view s) → Fine r.«end» (H.view s) (H.view t) := by
  intro n
  induction m : values.length - n generalizing n with
  | zero =>
    intro s t S ch k r walked run inv
    have high : (n : Int) ≥ Trellis.length values := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have empty : values.drop n = [] := List.drop_eq_nil_of_le (by omega)
    rw [empty] at walked
    cases walked
    rw [«claims».«runAll».eq_def] at run
    simp [high, pure_ok] at run
    subst run
    exact fine_goes inv (grows_refl _)
  | succ m more =>
    intro s t S ch k r walked run inv
    have small : n < values.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length values := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [List.drop_eq_getElem_cons small] at walked
    cases walked with
    | cons one rest =>
      rw [«claims».«runAll».eq_def] at run
      simp only [low, high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure,
        index_of values n _ (List.getElem?_eq_getElem small), ok_bind] at run
      obtain ⟨o, first, run⟩ := (bind_ok _ _ _).mp run
      have part := each _ (List.getElem_mem small) walk _ _ _ _ _ _ one first inv
      cases e : o.«end» with
      | «Goes» now =>
        rw [e] at run; simp only [bind_pure, pure_bind] at run
        obtain ⟨next, add, run⟩ := (bind_ok _ _ _).mp run
        have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
        subst this
        exact fine_after (part.2 now e).2 (more (n + 1) (by omega) _ _ _ _ _ _ rest run (part.2 now e).1)
      | «Left» => rw [e] at run part; simp only [pure_ok, Except.ok.injEq] at run; subst run; rw [e]; exact fine_left _ _
      | «Stopped» => rw [e] at run; simp only [pure_ok, Except.ok.injEq] at run; subst run; rw [e]; exact fine_stopped _ _
      | «Barred» => exact absurd e part.1

theorem exprs_walked (walk : W) (items : List TE) : ∀ (n : Nat) (s t : σ),
    («linear».«exprs» H.flow H.types H.abort walk items n : E σ ε Unit) s = some (.ok (), t) →
    Walked H walk (items.drop n) s t := by
  intro n
  induction m : items.length - n generalizing n with
  | zero =>
    intro s t run
    have high : (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«exprs».eq_def] at run
    simp [high, pure_run] at run
    subst run
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil _
  | succ m more =>
    intro s t run
    have small : n < items.length := by omega
    have high : ¬ (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«exprs».eq_def] at run
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of items n _ (List.getElem?_eq_getElem small), lifted_value] at run
    obtain ⟨_, s1, one, run⟩ := then_ok run
    obtain ⟨n', s2, add, run⟩ := then_ok run
    obtain ⟨_, s3, rest, run⟩ := then_ok run
    obtain ⟨_, rfl⟩ := pure_state run
    have keep := lift_state add
    subst keep
    have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ (lift_eq add); omega
    subst this
    rw [List.drop_eq_getElem_cons small]
    exact .cons one (more (n + 1) (by omega) _ _ rest)

theorem fields_walked (walk : W) (items : List «typed».«TFieldValue») : ∀ (n : Nat) (s t : σ),
    («linear».«fields» H.flow H.types H.abort walk items n : E σ ε Unit) s = some (.ok (), t) →
    Walked H walk ((items.map fieldValue).drop n) s t := by
  intro n
  induction m : items.length - n generalizing n with
  | zero =>
    intro s t run
    have high : (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«fields».eq_def] at run
    simp [high, pure_run] at run
    subst run
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    exact .nil _
  | succ m more =>
    intro s t run
    have small : n < items.length := by omega
    have high : ¬ (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«fields».eq_def] at run
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of items n _ (List.getElem?_eq_getElem small), lifted_value] at run
    have shape : items[n] = .«TFieldValue» (match items[n] with | .«TFieldValue» a _ => a) (fieldValue items[n]) := by
      cases items[n]; rfl
    rw [shape] at run
    dsimp only at run
    obtain ⟨_, s1, one, run⟩ := then_ok run
    obtain ⟨n', s2, add, run⟩ := then_ok run
    obtain ⟨_, s3, rest, run⟩ := then_ok run
    obtain ⟨_, rfl⟩ := pure_state run
    have keep := lift_state add
    subst keep
    have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ (lift_eq add); omega
    subst this
    rw [List.drop_eq_getElem_cons (by simpa using small), List.getElem_map]
    exact .cons one (more (n + 1) (by omega) _ _ rest)

theorem items_walked (walk : W) (items : List «typed».«TItem») : ∀ (n : Nat) (s t : σ),
    («linear».«listItems» H.flow H.types H.abort walk items n : E σ ε Unit) s = some (.ok (), t) →
    Walked H walk ((items.map itemValue).drop n) s t := by
  intro n
  induction m : items.length - n generalizing n with
  | zero =>
    intro s t run
    have high : (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«listItems».eq_def] at run
    simp [high, pure_run] at run
    subst run
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    exact .nil _
  | succ m more =>
    intro s t run
    have small : n < items.length := by omega
    have high : ¬ (n : Int) ≥ Trellis.length items := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«listItems».eq_def] at run
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of items n _ (List.getElem?_eq_getElem small), lifted_value] at run
    have shape : items[n] = .«TItem» (match items[n] with | .«TItem» a _ => a) (itemValue items[n]) := by
      cases items[n]; rfl
    rw [shape] at run
    dsimp only at run
    obtain ⟨_, s1, one, run⟩ := then_ok run
    obtain ⟨n', s2, add, run⟩ := then_ok run
    obtain ⟨_, s3, rest, run⟩ := then_ok run
    obtain ⟨_, rfl⟩ := pure_state run
    have keep := lift_state add
    subst keep
    have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ (lift_eq add); omega
    subst this
    rw [List.drop_eq_getElem_cons (by simpa using small), List.getElem_map]
    exact .cons one (more (n + 1) (by omega) _ _ rest)

theorem body_falls (body : TB) (S S' : List Text) (ch : List Int) (k : Int) (r : Run)
    (run : «claims».«runBody» body S ch k = some (.ok r)) (goes : r.«end» = .«Goes» S') :
    «linear».«leaves» body = some (.ok false) := by
  rw [«claims».«runBody».eq_def] at run
  rw [«linear».«leaves».eq_def]
  cases body with
  | «TExprBody» _ => rfl
  | «TBlockBody» code =>
    simp only [bind_pure, pure_bind] at run ⊢
    exact block_falls code _ _ _ _ _ run goes

theorem arm_fine (walk : W) (p : «typed».«TPattern») (body : TB) (part : BodyFine H body)
    (spent next : Map Text Bool) (s t : σ) (S S' : List Text) (ch : List Int) (k : Int) (r : Run)
    (walked : («linear».«armSpent» H.flow H.types H.abort walk p body spent : E σ ε _) s = some (.ok next, t))
    (bound : «claims».«matched» p S = some (.ok S')) (run : «claims».«runBody» body S' ch k = some (.ok r))
    (inv : Held S (H.view s)) :
    Fine r.«end» (H.view s) («record bound spent».mk (H.view s).«bound» next) ∧
      (∀ n, (spent.get n).getD false = true → (next.get n).getD false = true) := by
  rw [«linear».«armSpent».eq_def] at walked
  simp only [bind_pure, pure_bind] at walked
  obtain ⟨_, s1, one, walked⟩ := then_ok walked
  obtain ⟨_, s2, two, walked⟩ := then_ok walked
  have named := matched_one H walk p _ _ _ _ one bound inv
  have after := part walk _ _ _ _ _ _ two run named.1
  have asked : ∃ b, «linear».«leaves» body = some (.ok b) ∧
      (b = true → next = spent) ∧ (b = false → (∀ n, (spent.get n).getD false = true → (next.get n).getD false = true) ∧
        ∀ n, Spent (H.view s2) n → (next.get n).getD false = true) := by
    obtain ⟨b, s3, left, walked⟩ := then_ok walked
    have keep := lift_state left
    subst keep
    refine ⟨b, lift_eq left, fun yes => ?_, fun no => ?_⟩
    · subst yes
      simp only [if_true] at walked
      exact (pure_state walked).1.symm
    · subst no
      simp only [Bool.false_eq_true, if_false, pure_bind] at walked
      obtain ⟨names, s4, told, walked⟩ := then_ok walked
      rw [H.names] at told
      cases told
      try simp only [pure_bind, bind_pure] at walked
      have joined := both_has _ _ _ (lift_eq walked)
      exact joined
  obtain ⟨b, left, yes, no⟩ := asked
  refine ⟨⟨after.1, fun S'' goes => ?_⟩, ?_⟩
  · have := body_falls body _ _ _ _ _ run goes
    rw [left] at this
    cases this
    have at2 := after.2 S'' goes
    exact ⟨fun n bn ns => at2.1 n (at2.2 n (named.2 n bn)) (fun a => ns ((no rfl).2 n a)), fun _ h => h⟩
  · cases b
    · exact (no rfl).1
    · rw [yes rfl]; exact fun _ h => h

theorem arms_walked (walk : W) (arms : List «typed».«TArm») (before : Names) :
    ∀ (n : Nat) (spent made : Map Text Bool) (s t : σ),
      («linear».«armsFrom» H.flow H.types H.abort walk arms n before spent : E σ ε _) s = some (.ok made, t) →
      (∀ a p b, .«TArm» a p b ∈ arms → BodyFine H b) →
      (∀ m, (spent.get m).getD false = true → (made.get m).getD false = true) ∧
      ∀ (i : Nat) (small : i < arms.length), n ≤ i → ∀ a p b, arms[i] = .«TArm» a p b →
        ∀ (S S' : List Text) (ch : List Int) (k : Int) (r : Run), Held S before →
          «claims».«matched» p S = some (.ok S') → «claims».«runBody» b S' ch k = some (.ok r) →
          Fine r.«end» before («record bound spent».mk before.«bound» made) := by
  intro n
  induction m : arms.length - n generalizing n with
  | zero =>
    intro spent made s t walked _
    have high : (n : Int) ≥ Trellis.length arms := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«armsFrom».eq_def] at walked
    simp [high, pure_run] at walked
    obtain ⟨rfl, _⟩ := walked
    exact ⟨fun _ h => h, fun i small le => by omega⟩
  | succ m more =>
    intro spent made s t walked each
    have small : n < arms.length := by omega
    have high : ¬ (n : Int) ≥ Trellis.length arms := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«armsFrom».eq_def] at walked
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of arms n _ (List.getElem?_eq_getElem small), lifted_value] at walked
    obtain ⟨_, s1, set, walked⟩ := then_ok walked
    obtain ⟨t', put, seen⟩ := H.setNames before s
    rw [put] at set
    cases set
    cases shape : arms[n] with
    | «TArm» a p b =>
      rw [shape] at walked
      dsimp only at walked
      obtain ⟨joined, s2, one, walked⟩ := then_ok walked
      obtain ⟨n', s3, add, walked⟩ := then_ok walked
      have keep := lift_state add
      subst keep
      have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ (lift_eq add); omega
      subst this
      have again := walked
      have later := more (n + 1) (by omega) joined made _ _ again each
      have part := each a p b (shape ▸ List.getElem_mem small)
      have grows : ∀ m, (spent.get m).getD false = true → (joined.get m).getD false = true := by
        rw [«linear».«armSpent».eq_def] at one
        simp only [bind_pure, pure_bind] at one
        obtain ⟨_, x1, _, one⟩ := then_ok one
        obtain ⟨_, x2, _, one⟩ := then_ok one
        obtain ⟨c, x3, _, one⟩ := then_ok one
        cases c
        · try simp only [Bool.false_eq_true, if_false, pure_bind] at one
          obtain ⟨names, x4, _, one⟩ := then_ok one
          try simp only [pure_bind, bind_pure] at one
          exact (both_has _ _ _ (lift_eq one)).1
        · simp only [if_true] at one
          rw [(pure_state one).1]
          exact fun _ h => h
      refine ⟨fun m h => later.1 m (grows m h), fun i hi le a' p' b' at' S S' ch k r inv bound run => ?_⟩
      by_cases here : i = n
      · subst here
        rw [shape] at at'
        cases at'
        have this := (arm_fine H walk p b part spent joined _ _ S S' ch k r one bound run (by rw [seen]; exact inv)).1
        rw [seen] at this
        exact fine_spent this (fun m h => later.1 m h)
      · exact later.2 i hi (by omega) a' p' b' at' S S' ch k r inv bound run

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

theorem ok_pure_bind {α β : Type} (a : α) (f : α → M β) : (pure a >>= f : M β) = f a := pure_bind a f

theorem field_smaller (f : «typed».«TFieldValue») : sizeOf (fieldValue f) < sizeOf f := by
  cases f; simp [fieldValue] <;> omega

theorem item_smaller (f : «typed».«TItem») : sizeOf (itemValue f) < sizeOf f := by
  cases f; simp [itemValue] <;> omega

theorem match_fine (walk : W) (arms : List «typed».«TArm»)
    (each : ∀ a p b, .«TArm» a p b ∈ arms → BodyFine H b)
    (s t : σ) (S : List Text) (ch : List Int) (k : Int) (r : Run)
    (walked : («linear».«matchArms» H.flow H.types H.abort walk arms : E σ ε Unit) s = some (.ok (), t))
    (run : «claims».«runArm» arms S ch k = some (.ok r)) (inv : Held S (H.view s)) :
    Fine r.«end» (H.view s) (H.view t) := by
  rw [«linear».«matchArms».eq_def] at walked
  obtain ⟨before, s1, asked, walked⟩ := then_ok walked
  rw [H.names] at asked
  cases asked
  simp only [pure_bind] at walked
  obtain ⟨made, s2, joined, walked⟩ := then_ok walked
  obtain ⟨_, s3, set, walked⟩ := then_ok walked
  obtain ⟨_, rfl⟩ := pure_state walked
  obtain ⟨t', put, seen⟩ := H.setNames («record bound spent».mk (H.view s).«bound» made) s2
  rw [put] at set
  cases set
  rw [seen]
  rw [«claims».«runArm».eq_def] at run
  by_cases none : (Trellis.length arms == 0) = true
  · simp only [none, if_true, pure_ok, Except.ok.injEq] at run
    subst run; exact fine_stopped _ _
  · simp only [none, Bool.false_eq_true, if_false, pure_bind] at run
    have taken : ∀ i : Int, (Trellis.index arms i >>= fun arm =>
          match arm with
          | .«TArm» _ pattern body => do
            let names ← «claims».«matched» pattern S
            let next ← Trellis.add k 1
            «claims».«runBody» body names ch next) = some (.ok r) →
        Fine r.«end» (H.view s) («record bound spent».mk (H.view s).«bound» made) := by
      intro i run
      obtain ⟨arm, at', run⟩ := (bind_ok _ _ _).mp run
      obtain ⟨_, got⟩ := index_ok _ _ _ at'
      obtain ⟨small, is⟩ := List.getElem?_eq_some_iff.mp got
      obtain ⟨a, p, b⟩ := arm
      dsimp only at run
      obtain ⟨names, matched, run⟩ := (bind_ok _ _ _).mp run
      obtain ⟨next, _, run⟩ := (bind_ok _ _ _).mp run
      have all := arms_walked H walk arms (H.view s) 0 (H.view s).«spent» made _ _ joined each
      exact all.2 _ small (by omega) a p b is _ _ _ _ _ inv matched run
    try simp only [pure_bind, bind_pure] at run
    obtain ⟨chosen, _, run⟩ := (bind_ok _ _ _).mp run
    try simp only [pure_bind, bind_pure] at run
    split at run
    · split at run <;> exact taken _ run
    · exact taken _ run

theorem silent (walk : W) (line : Int) (id : Text) :
    («linear».«instance» H.flow H.types H.abort walk line id [] : E σ ε Unit) = pure () := by
  rw [«linear».«instance».eq_def]
  simp [Trellis.map, Trellis.filter, Trellis.length, List.filterM, List.filterAuxM]

/-- The check that a mutable keeps no `once` value leaves the names alone. -/
theorem checked_bind (walk : W) (ty : M «shapes».«Type») (line : Int) (message : Text) (name : Text) (s t : σ)
    (run : ((liftM ty : E σ ε _) >>= fun kind => «linear».«linear» H.types walk kind >>= fun holds =>
      if holds = true then
        (Trellis.stopped (H.abort.«abort» walk.path line message) : E σ ε Unit) >>= fun _ =>
          «linear».«bind» H.flow name >>= fun _ => pure ()
      else «linear».«bind» H.flow name >>= fun _ => pure ()) s = some (.ok (), t)) :
    («linear».«bind» H.flow name : E σ ε Unit) s = some (.ok (), t) := by
  obtain ⟨kind, s1, h1, r1⟩ := then_ok run
  have keep1 : s1 = s := lift_state h1
  rw [keep1] at r1
  obtain ⟨holds, s2, h2, r2⟩ := then_ok r1
  unfold «linear».«linear» at h2
  try simp only [bind_pure, pure_bind] at h2
  have keep2 : s2 = s := holds_keeps H _ _ _ _ _ _ h2
  rw [keep2] at r2
  cases holds
  · simp only [Bool.false_eq_true, if_false] at r2
    obtain ⟨_, s3, h3, r3⟩ := then_ok r2
    have keep3 : t = s3 := (pure_state r3).2
    rw [keep3]; exact h3
  · simp only [if_true] at r2
    obtain ⟨_, _, stopped, _⟩ := then_ok r2
    exact absurd stopped (stops H _ _ _ _ _ _)

theorem either_fine (walk : W) (yes no : TE) (first_ : ExprFine H yes) (second_ : ExprFine H no)
    (s t : σ) (walked : («linear».«either» H.flow H.types H.abort walk yes no : E σ ε Unit) s = some (.ok (), t))
    (S : List Text) (ch : List Int) (k : Int) (r : Run) (inv : Held S (H.view s))
    (run : «claims».«runExpr» yes S ch k = some (.ok r) ∨ «claims».«runExpr» no S ch k = some (.ok r)) :
    Fine r.«end» (H.view s) (H.view t) := by
  rw [«linear».«either».eq_def] at walked
  obtain ⟨before, s1, a1, w1⟩ := then_ok walked
  rw [H.names] at a1
  cases a1
  try simp only [pure_bind] at w1
  obtain ⟨_, s2, one, w2⟩ := then_ok w1
  obtain ⟨names, s3, a2, w3⟩ := then_ok w2
  rw [H.names] at a2
  cases a2
  try simp only [pure_bind] at w3
  obtain ⟨_, s4, set1, w4⟩ := then_ok w3
  obtain ⟨t1, put, seen⟩ := H.setNames (H.view s) s2
  rw [put] at set1
  cases set1
  obtain ⟨_, s5, two, w5⟩ := then_ok w4
  obtain ⟨names2, s6, a3, w6⟩ := then_ok w5
  rw [H.names] at a3
  cases a3
  try simp only [pure_bind] at w6
  obtain ⟨made, s7, joined, w7⟩ := then_ok w6
  have keep : s7 = s5 := lift_state joined
  rw [keep] at w7
  obtain ⟨_, s8, set2, w8⟩ := then_ok w7
  obtain ⟨t2, put2, seen2⟩ := H.setNames («record bound spent».mk (H.view s).«bound» made) s5
  rw [put2] at set2
  have last : t = t2 := by
    have := (pure_state w8).2
    cases set2
    exact this
  rw [last, seen2]
  have has := both_has _ _ _ (lift_eq joined)
  rcases run with run | run
  · exact fine_merge (first_ walk _ _ _ _ _ _ one run inv) has.1
  · have part := second_ walk _ _ _ _ _ _ two run (by rw [seen]; exact inv)
    rw [seen] at part
    exact fine_merge part has.2

/-- The walk of what follows `else`. -/
def elseWalk (H : Handlers σ ε) (walk : W) (otherwise : «typed».«TElse») : E σ ε Unit :=
  match otherwise with
  | .«TNoElse» => pure ()
  | .«TElseIf» nested => «linear».«statement» H.flow H.types H.abort walk nested
  | .«TElseBlock» code => «linear».«block» H.flow H.types H.abort walk code

theorem carried_is (flag : Bool) (before made : Map Text Bool) (s t : σ)
    (run : («linear».«carried» H.flow flag before : E σ ε _) s = some (.ok made, t)) :
    t = s ∧ (flag = false → made = (H.view s).«spent») := by
  rw [«linear».«carried».eq_def] at run
  cases flag
  · simp only [Bool.false_eq_true, if_false, bind_pure] at run
    obtain ⟨names, s1, a1, r1⟩ := then_ok run
    rw [H.names] at a1
    cases a1
    have := pure_state r1
    exact ⟨this.2, fun _ => this.1.symm⟩
  · simp only [if_true, bind_pure] at run
    exact ⟨(pure_state run).2, fun h => by cases h⟩

theorem conditional_fine (walk : W) (yes : «typed».«TBlock») (otherwise : «typed».«TElse»)
    (s t : σ) (walked : («linear».«conditional» H.flow H.types H.abort walk yes otherwise : E σ ε Unit) s = some (.ok (), t))
    (S : List Text) (ch : List Int) (k : Int) (r : Run) (inv : Held S (H.view s))
    (taken : ∀ (u v : σ), («linear».«block» H.flow H.types H.abort walk yes : E σ ε Unit) u = some (.ok (), v) →
      «claims».«runBlock» yes S ch k = some (.ok r) → Held S (H.view u) → Fine r.«end» (H.view u) (H.view v))
    (other : ∀ (u v : σ), elseWalk H walk otherwise u = some (.ok (), v) →
      «claims».«runElse» otherwise S ch k = some (.ok r) → Held S (H.view u) → Fine r.«end» (H.view u) (H.view v))
    (run : «claims».«runBlock» yes S ch k = some (.ok r) ∨ «claims».«runElse» otherwise S ch k = some (.ok r)) :
    Fine r.«end» (H.view s) (H.view t) := by
  have is : («linear».«conditional» H.flow H.types H.abort walk yes otherwise : E σ ε Unit) = (do
      let before ← H.flow.«names» ()
      «linear».«block» H.flow H.types H.abort walk yes
      let returns ← (liftM («linear».«returns» yes) : E σ ε _)
      let first ← «linear».«carried» H.flow returns before.«spent»
      H.flow.«setNames» before
      elseWalk H walk otherwise
      let elseReturns ← (liftM («linear».«elseReturns» otherwise) : E σ ε _)
      let second ← «linear».«carried» H.flow elseReturns before.«spent»
      let made ← (liftM («linear».«both» first second) : E σ ε _)
      H.flow.«setNames» («record bound spent».mk before.«bound» made)
      pure ()) := by
    rw [«linear».«conditional».eq_def]
    cases otherwise <;> simp [elseWalk, pure_bind, bind_pure]
  rw [is] at walked
  obtain ⟨before, s1, a1, w1⟩ := then_ok walked
  rw [H.names] at a1
  cases a1
  obtain ⟨_, s2, one, w2⟩ := then_ok w1
  obtain ⟨ry, s3, a2, w3⟩ := then_ok w2
  have keep : s3 = s2 := lift_state a2
  rw [keep] at w3
  obtain ⟨first, s4, a3, w4⟩ := then_ok w3
  obtain ⟨keep4, first_is⟩ := carried_is H _ _ _ _ _ a3
  rw [keep4] at w4
  obtain ⟨_, s5, set1, w5⟩ := then_ok w4
  obtain ⟨t1, put, seen⟩ := H.setNames (H.view s) s2
  rw [put] at set1
  cases set1
  obtain ⟨_, s6, two, w6⟩ := then_ok w5
  obtain ⟨re, s7, a4, w7⟩ := then_ok w6
  have keep7 : s7 = s6 := lift_state a4
  rw [keep7] at w7
  obtain ⟨second, s8, a5, w8⟩ := then_ok w7
  obtain ⟨keep8, second_is⟩ := carried_is H _ _ _ _ _ a5
  rw [keep8] at w8
  obtain ⟨made, s9, joined, w9⟩ := then_ok w8
  have keep9 : s9 = s6 := lift_state joined
  rw [keep9] at w9
  obtain ⟨_, s10, set2, w10⟩ := then_ok w9
  obtain ⟨t2, put2, seen2⟩ := H.setNames («record bound spent».mk (H.view s).«bound» made) s6
  rw [put2] at set2
  have last : t = t2 := by
    have := (pure_state w10).2
    cases set2
    exact this
  rw [last, seen2]
  have has := both_has _ _ _ (lift_eq joined)
  rcases run with run | run
  · have part := taken _ _ one run inv
    refine ⟨part.1, fun S' goes => ?_⟩
    have falls := block_falls yes _ _ _ _ _ run goes
    have : ry = false := by
      have h := lift_eq a2
      rw [falls] at h
      cases h; rfl
    have mine := first_is this
    exact (fine_merge part (fun n hn => has.1 n (mine ▸ hn))).2 S' goes
  · have part := other _ _ two run (by rw [seen]; exact inv)
    rw [seen] at part
    refine ⟨part.1, fun S' goes => ?_⟩
    have falls := else_falls otherwise _ _ _ _ _ run goes
    have : re = false := by
      have h := lift_eq a4
      rw [falls] at h
      cases h; rfl
    have mine := second_is this
    exact (fine_merge part (fun n hn => has.2 n (mine ▸ hn))).2 S' goes

theorem option_fine (walk : W) (v : Option TE) (each : ∀ x, v = some x → ExprFine H x)
    (s t : σ) (S : List Text) (ch : List Int) (k : Int) (r : Run)
    (walked : («linear».«option» H.flow H.types H.abort walk v : E σ ε Unit) s = some (.ok (), t))
    (run : «claims».«runOption» v S ch k = some (.ok r)) (inv : Held S (H.view s)) :
    Fine r.«end» (H.view s) (H.view t) := by
  rw [«linear».«option».eq_def] at walked
  rw [«claims».«runOption».eq_def] at run
  cases v with
  | none =>
    simp only [bind_pure, pure_bind, pure_run] at walked
    simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at run
    cases walked; subst run; exact fine_goes inv (grows_refl _)
  | some x =>
    simp only [bind_pure, pure_bind] at walked run
    obtain ⟨_, s1, one, walked⟩ := then_ok walked
    obtain ⟨_, rfl⟩ := pure_state walked
    exact each x rfl walk _ _ _ _ _ _ one run inv

/-- One part and then what follows it, where the walk takes them in turn. -/
theorem then_fine {o r : Run} {A N M : Names} (first : Fine o.«end» A N)
    (stays : (∀ S, o.«end» ≠ .«Goes» S) → r = o)
    (rest : ∀ now, o.«end» = .«Goes» now → Held now N → Fine r.«end» N M) : Fine r.«end» A M := by
  cases e : o.«end» with
  | «Goes» now => exact fine_after (first.2 now e).2 (rest now e (first.2 now e).1)
  | «Left» => rw [stays (by rw [e]; intro S h; cases h), e]; exact fine_left _ _
  | «Stopped» => rw [stays (by rw [e]; intro S h; cases h), e]; exact fine_stopped _ _
  | «Barred» => exact absurd e first.1

syntax "stays " ident ident : tactic
macro_rules
  | `(tactic| stays $h:ident $o:ident) => `(tactic|
      (intro ne
       cases e : «record at end».«end» $o:ident with
       | «Goes» n => exact absurd e (ne n)
       | «Left» => rw [e] at $h:ident; exact ((pure_ok _ _).mp $h |> fun x => by cases x; rfl)
       | «Stopped» => rw [e] at $h:ident; exact ((pure_ok _ _).mp $h |> fun x => by cases x; rfl)
       | «Barred» => rw [e] at $h:ident; exact ((pure_ok _ _).mp $h |> fun x => by cases x; rfl)))

theorem run_exprs (walk : W) (values : List TE) (each : ∀ x ∈ values, ExprFine H x)
    (s t : σ) (S : List Text) (ch : List Int) (k : Int) (r : Run)
    (walked : Walked H walk values s t) (run : «claims».«runAll» values 0 S ch k = some (.ok r))
    (inv : Held S (H.view s)) : Fine r.«end» (H.view s) (H.view t) :=
  all_fine H walk values each 0 _ _ _ _ _ _ (by simpa using walked) run inv

theorem statements_fine (H : Handlers σ ε) (walk : W) (statements : List TS)
    (each : ∀ x ∈ statements, ∀ (walk : W) (s t : σ) (S : List Text) (ch : List Int) (k : Int) (r : Run),
      («linear».«statement» H.flow H.types H.abort walk x : E σ ε Unit) s = some (.ok (), t) →
      «claims».«runStatement» x S ch k = some (.ok r) → Held S (H.view s) → Fine r.«end» (H.view s) (H.view t)) :
    ∀ (n : Nat) (s t : σ) (S : List Text) (ch : List Int) (k : Int) (r : Run),
      («linear».«statementsFrom» H.flow H.types H.abort walk statements n : E σ ε Unit) s = some (.ok (), t) →
      «claims».«runStatements» statements n S ch k = some (.ok r) → Held S (H.view s) →
      Fine r.«end» (H.view s) (H.view t) := by
  intro n
  induction m : statements.length - n generalizing n with
  | zero =>
    intro s t S ch k r walked run inv
    have high : (n : Int) ≥ Trellis.length statements := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«statementsFrom».eq_def] at walked
    rw [«claims».«runStatements».eq_def] at run
    simp [high, pure_run] at walked
    simp [high, pure_ok] at run
    subst walked run
    exact fine_goes inv (grows_refl _)
  | succ m more =>
    intro s t S ch k r walked run inv
    have small : n < statements.length := by omega
    have low : ¬ (n : Int) < 0 := by omega
    have high : ¬ (n : Int) ≥ Trellis.length statements := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«statementsFrom».eq_def] at walked
    rw [«claims».«runStatements».eq_def] at run
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of statements n _ (List.getElem?_eq_getElem small), lifted_value] at walked
    simp only [low, high, decide_false, Bool.false_eq_true, Bool.or_self, if_false, pure_bind, bind_pure,
      index_of statements n _ (List.getElem?_eq_getElem small), ok_bind] at run
    obtain ⟨_, s1, one, walked⟩ := then_ok walked
    obtain ⟨n', s2, add, walked⟩ := then_ok walked
    obtain ⟨_, s3, rest, walked⟩ := then_ok walked
    obtain ⟨_, rfl⟩ := pure_state walked
    have keep := lift_state add
    subst keep
    have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ (lift_eq add); omega
    subst this
    obtain ⟨o, first, run⟩ := (bind_ok _ _ _).mp run
    have part := each _ (List.getElem_mem small) walk _ _ _ _ _ _ one first inv
    refine then_fine part (by stays run o) (fun now e within => ?_)
    rw [e] at run; simp only [bind_pure, pure_bind] at run
    obtain ⟨next, add', run⟩ := (bind_ok _ _ _).mp run
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add'; omega
    subst this
    exact more (n + 1) (by omega) _ _ _ _ _ _ rest run within
/-! ## Bodies of their own -/

theorem bind_all (params : List Text) : ∀ (n : Nat) (s t : σ),
    («linear».«bindAll» H.flow params n : E σ ε Unit) s = some (.ok (), t) →
    ∀ x, Bound (H.view t) x → Bound (H.view s) x ∨ x ∈ params := by
  intro n
  induction m : params.length - n generalizing n with
  | zero =>
    intro s t h x bx
    have high : (n : Int) ≥ Trellis.length params := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«bindAll».eq_def] at h
    simp [high, pure_run] at h
    subst h
    exact .inl bx
  | succ m more =>
    intro s t h x bx
    have small : n < params.length := by omega
    have high : ¬ (n : Int) ≥ Trellis.length params := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«bindAll».eq_def] at h
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of params n _ (List.getElem?_eq_getElem small), lifted_value] at h
    obtain ⟨_, s1, one, h⟩ := then_ok h
    obtain ⟨n', s2, add, h⟩ := then_ok h
    obtain ⟨_, s3, h, last⟩ := then_ok h
    obtain ⟨_, rfl⟩ := pure_state last
    have keep := lift_state add
    subst keep
    have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ (lift_eq add); omega
    subst this
    rcases more (n + 1) (by omega) _ _ h x bx with old | later
    · unfold «linear».«bind» at one
      obtain ⟨names, u1, asked, one⟩ := then_ok one
      rw [H.names] at asked
      cases asked
      simp only [pure_bind] at one
      obtain ⟨_, u2, set, one⟩ := then_ok one
      obtain ⟨t', put, seen⟩ := H.setNames («record bound spent».mk ((H.view s).«bound».set params[n] true)
        ((H.view s).«spent».remove params[n])) s
      rw [put] at set
      cases set
      obtain ⟨_, rfl⟩ := pure_state one
      by_cases same : x = params[n]
      · exact .inr (same ▸ List.getElem_mem small)
      · refine .inl ?_
        unfold Bound at old ⊢
        rw [seen] at old
        simpa [Map.get_set_other _ _ _ _ same] using old
    · exact .inr later

/-- The walk of a function value or a clause leaves the names as they were, and
walks the body from a state where only its parameters are bound. -/
theorem function_walked (walk : W) (params : List Text) (body : TB) (s t : σ)
    (h : («linear».«function» H.flow H.types H.abort walk params body : E σ ε Unit) s = some (.ok (), t)) :
    H.view t = H.view s ∧ ∃ u v, («linear».«walkBody» H.flow H.types H.abort walk body : E σ ε Unit) u = some (.ok (), v)
      ∧ Held params (H.view u) := by
  rw [«linear».«function».eq_def] at h
  try simp only [bind_pure, pure_bind] at h
  obtain ⟨outer, s1, asked, h⟩ := then_ok h
  rw [H.names] at asked
  cases asked
  try simp only [pure_bind] at h
  obtain ⟨_, s2, fresh, h⟩ := then_ok h
  obtain ⟨_, s3, all, h⟩ := then_ok h
  obtain ⟨_, s4, walked, h⟩ := then_ok h
  obtain ⟨_, s5, back, h⟩ := then_ok h
  obtain ⟨_, rfl⟩ := pure_state h
  obtain ⟨t', put, seen⟩ := H.setNames (H.view s) s4
  rw [put] at back
  cases back
  refine ⟨seen, _, _, walked, fun x bx _ => ?_⟩
  obtain ⟨t0, put0, seen0⟩ := H.setNames («record bound spent».mk Map.empty Map.empty) s
  rw [put0] at fresh
  cases fresh
  rcases bind_all H params 0 _ _ all x bx with old | mine
  · unfold Bound at old
    rw [seen0] at old
    simp [Map.get_empty] at old
  · exact mine

def clauseBody : «typed».«TClause» → TB
  | .«TClause» _ _ _ _ _ _ body _ _ => body

def clauseHeld : «typed».«TClause» → List Text
  | .«TClause» _ _ _ kind _ params _ _ _ => if kind == text "final" then params else params ++ [text "resume"]

theorem clauseNames_is (kind : Text) (params : List Text) :
    «claims».«clauseNames» kind params = pure (if kind == text "final" then params else params ++ [text "resume"]) := by
  unfold «claims».«clauseNames»
  split <;> simp

theorem clauseBody_smaller (c : «typed».«TClause») : sizeOf (clauseBody c) < sizeOf c := by
  cases c; simp [clauseBody]; omega

theorem handlers_walked (walk : W) (clauses : List «typed».«TClause») : ∀ (n : Nat) (s t : σ),
    («linear».«handlers» H.flow H.types H.abort walk clauses n : E σ ε Unit) s = some (.ok (), t) →
    H.view t = H.view s ∧ ∀ c ∈ clauses.drop n, ∃ u v,
      («linear».«walkBody» H.flow H.types H.abort walk (clauseBody c) : E σ ε Unit) u = some (.ok (), v)
      ∧ Held (clauseHeld c) (H.view u) := by
  intro n
  induction m : clauses.length - n generalizing n with
  | zero =>
    intro s t h
    have high : (n : Int) ≥ Trellis.length clauses := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    have empty : clauses.drop n = [] := List.drop_eq_nil_of_le (by omega)
    rw [«linear».«handlers».eq_def] at h
    simp [high, pure_run] at h
    subst h
    exact ⟨rfl, fun c member => by rw [empty] at member; cases member⟩
  | succ m more =>
    intro s t h
    have small : n < clauses.length := by omega
    have high : ¬ (n : Int) ≥ Trellis.length clauses := by
      unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega
    rw [«linear».«handlers».eq_def] at h
    simp only [high, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of clauses n _ (List.getElem?_eq_getElem small), lifted_value] at h
    rw [List.drop_eq_getElem_cons small]
    cases shape : clauses[n] with
    | «TClause» a b c kind e params body g i =>
      rw [shape] at h
      dsimp only at h
      obtain ⟨_, s0, one, later⟩ := then_ok h
      obtain ⟨info, s0a, asked, after⟩ := then_ok later
      have keep := effect_keeps H _ _ _ _ _ asked
      rw [keep] at after
      obtain ⟨operation, s0b, indexed, branch⟩ := then_ok after
      have keep := lift_state indexed
      rw [keep] at branch
      have noted : ∃ s1, H.view s1 = H.view s0 ∧
          (do
            let next ← (liftM (Trellis.add (n : Int) (1 : Int)) : E σ ε Int)
            «linear».«handlers» H.flow H.types H.abort walk clauses next
            pure ()) s1 = some (.ok (), t) := by
        split at branch
        · try simp only [bind_assoc, pure_bind] at branch
          obtain ⟨_, s1, told, rest⟩ := then_ok branch
          exact ⟨s1, H.handled _ _ _ told, rest⟩
        · try simp only [pure_bind] at branch
          exact ⟨_, rfl, branch⟩
      obtain ⟨s1, same, last⟩ := noted
      obtain ⟨n', s2, add, h⟩ := then_ok last
      have keep := lift_state add
      subst keep
      have : n' = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ (lift_eq add); omega
      subst this
      have own : H.view s0 = H.view s ∧ ∃ u v,
          («linear».«walkBody» H.flow H.types H.abort walk body : E σ ε Unit) u = some (.ok (), v)
          ∧ Held (if kind == text "final" then params else params ++ [text "resume"]) (H.view u) := by
        rw [«linear».«handler».eq_def] at one
        split at one
        next final =>
          try simp only [bind_pure, pure_bind] at one
          obtain ⟨_, s3, f, one⟩ := then_ok one
          obtain ⟨_, rfl⟩ := pure_state one
          rw [if_pos final]
          exact function_walked H walk _ _ _ _ f
        next other =>
          try simp only [bind_pure, pure_bind] at one
          obtain ⟨_, s3, f, one⟩ := then_ok one
          obtain ⟨_, rfl⟩ := pure_state one
          rw [if_neg other]
          exact function_walked H walk _ _ _ _ f
      obtain ⟨_, s5, h, last⟩ := then_ok h
      obtain ⟨_, rfl⟩ := pure_state last
      have later := more (n + 1) (by omega) _ _ h
      refine ⟨later.1.trans (same.trans own.1), fun c' member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact own.2
      · exact later.2 c' member

theorem leaving_fine (o r : Run) (A N : Names) (h : «claims».«leaving» o = some (.ok r)) (fine : Fine o.«end» A N) :
    Fine r.«end» A N := by
  obtain ⟨at', e⟩ := o
  unfold «claims».«leaving» at h
  cases e <;> simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at h <;> subst h
  · exact fine_left _ _
  · exact fine
  · exact fine
  · exact fine

/-- A `try` is fine where its block is and each body of a clause is. -/
theorem try_fine (walk : W) (tried : «typed».«TBlock») (clauses : List «typed».«TClause») (S ch : List _) (k : Int)
    (r : Run) (A N : Names)
    (bodies : ∀ c ∈ clauses, ∀ (k : Int) (o : Run), «claims».«runBody» (clauseBody c) (clauseHeld c) ch k = some (.ok o) →
      o.«end» ≠ .«Barred»)
    (block : ∀ (k : Int) (o : Run), «claims».«runBlock» tried S ch k = some (.ok o) → Fine o.«end» A N)
    (run : «claims».«runTry» tried clauses S ch k = some (.ok r)) : Fine r.«end» A N := by
  have through : ∀ (j : Int), («claims».«runBlock» tried S ch j >>= fun o => «claims».«leaving» o) = some (.ok r) →
      Fine r.«end» A N := by
    intro j h
    obtain ⟨o, ran, h⟩ := (bind_ok _ _ _).mp h
    exact leaving_fine o r A N h (block _ _ ran)
  rw [«claims».«runTry».eq_def] at run
  obtain ⟨chosen, _, run⟩ := (bind_ok _ _ _).mp run
  simp only [pure_bind] at run
  simp only [if_true] at run
  split at run
  · obtain ⟨j, _, run⟩ := (bind_ok _ _ _).mp run
    exact through j run
  split at run
  · obtain ⟨j, _, run⟩ := (bind_ok _ _ _).mp run
    exact through j run
  obtain ⟨j, _, run⟩ := (bind_ok _ _ _).mp run
  obtain ⟨c, at', run⟩ := (bind_ok _ _ _).mp run
  have member : c ∈ clauses := by
    unfold «index» at at'
    split at at'
    · cases at'
    · split at at'
      · cases at'
        exact List.mem_of_getElem? (by assumption)
      · cases at'
  cases shape : c with
  | «TClause» a b d kind e params body g i =>
    rw [shape] at run member
    dsimp only at run
    obtain ⟨j', named, run⟩ := (bind_ok _ _ _).mp run
    rw [clauseNames_is, pure_ok] at named
    have names : j' = clauseHeld c := by rw [shape]; simpa [clauseHeld] using named.symm
    rw [names] at run
    obtain ⟨_, _, run⟩ := (bind_ok _ _ _).mp run
    obtain ⟨o, ran, run⟩ := (bind_ok _ _ _).mp run
    have clean := bodies _ member _ _ (by rw [shape] at ran; exact ran)
    cases e : o.«end» with
    | «Barred» => exact absurd e clean
    | _ => rw [e] at run; exact through _ run

mutual

theorem expr_fine (H : Handlers σ ε) : (x : TE) → ExprFine H x
  | .«TExpr» line kind coercion node => by
    intro walk s t S ch k r walked run inv
    rw [«linear».«expr».eq_def] at walked
    rw [«claims».«runExpr».eq_def] at run
    simp only [bind_pure, pure_bind] at walked run
    cases shape : node with
    | «TIs» x y z =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact expr_fine H x walk _ _ _ _ _ _ two run inv
    | «TDecode» x y =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact expr_fine H x walk _ _ _ _ _ _ two run inv
    | «TEncode» x y =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact expr_fine H x walk _ _ _ _ _ _ two run inv
    | «TNot» x =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact expr_fine H x walk _ _ _ _ _ _ two run inv
    | «TNegate» x =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact expr_fine H x walk _ _ _ _ _ _ two run inv
    | «TLiteral» x =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact expr_fine H x walk _ _ _ _ _ _ two run inv
    | «TField» x y =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact expr_fine H x walk _ _ _ _ _ _ two run inv
    | «TBuiltin» y xs z =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact run_exprs H walk xs (fun z hz => expr_fine H z) _ _ _ _ _ _ (by simpa using exprs_walked H walk xs 0 _ _ two) run inv
    | «TPerform» x y z xs w =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, s2, three, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      rw [given_keeps H walk _ _ _ _ 0 _ _ three]
      exact run_exprs H walk xs (fun z hz => expr_fine H z) _ _ _ _ _ _ (by simpa using exprs_walked H walk xs 0 _ _ two) run inv
    | «TConstruct» y xs =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact run_exprs H walk xs (fun z hz => expr_fine H z) _ _ _ _ _ _ (by simpa using exprs_walked H walk xs 0 _ _ two) run inv
    | «TInt» x =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      simp only [pure_run] at walked
      simp only [pure_ok, Except.ok.injEq] at run
      cases walked; subst run; exact fine_goes inv (grows_refl _)
    | «TNum» x =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      simp only [pure_run] at walked
      simp only [pure_ok, Except.ok.injEq] at run
      cases walked; subst run; exact fine_goes inv (grows_refl _)
    | «TStr» x =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      simp only [pure_run] at walked
      simp only [pure_ok, Except.ok.injEq] at run
      cases walked; subst run; exact fine_goes inv (grows_refl _)
    | «TBool» x =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      simp only [pure_run] at walked
      simp only [pure_ok, Except.ok.injEq] at run
      cases walked; subst run; exact fine_goes inv (grows_refl _)
    | «TConstantRef» x =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      simp only [pure_run] at walked
      simp only [pure_ok, Except.ok.injEq] at run
      cases walked; subst run; exact fine_goes inv (grows_refl _)
    | «TConstructValue» x y =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      simp only [pure_run] at walked
      simp only [pure_ok, Except.ok.injEq] at run
      cases walked; subst run; exact fine_goes inv (grows_refl _)
    | «TNullary» x =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      simp only [pure_run] at walked
      simp only [pure_ok, Except.ok.injEq] at run
      cases walked; subst run; exact fine_goes inv (grows_refl _)
    | «TLambda» x y z =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, f, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      obtain ⟨same, u, v, body⟩ := function_walked H walk _ _ _ _ f
      obtain ⟨c, _, run⟩ := (bind_ok _ _ _).mp run
      split at run
      · obtain ⟨j, _, run⟩ := (bind_ok _ _ _).mp run
        simp only [pure_ok, Except.ok.injEq] at run
        subst run; rw [same]; exact fine_goes inv (grows_refl _)
      · obtain ⟨j, _, run⟩ := (bind_ok _ _ _).mp run
        obtain ⟨o, ran, run⟩ := (bind_ok _ _ _).mp run
        have part := body_fine H y walk _ _ _ _ _ _ body.1 ran body.2
        cases e : o.«end» with
        | «Barred» => exact absurd e part.1
        | _ =>
          rw [e] at run; simp only [pure_ok, Except.ok.injEq] at run
          subst run; rw [same]; exact fine_goes inv (grows_refl _)
    | «TLetIn» x y =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      simp only [pure_ok, Except.ok.injEq] at run
      subst run; exact fine_stopped _ _
    | «TLocal» name =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      obtain ⟨once, told, reading⟩ := (bind_ok _ _ _).mp run
      obtain ⟨is, u, asked, walked⟩ := then_ok walked
      unfold «linear».«linear» at asked
      try simp only [bind_pure, pure_bind] at asked
      have keep := holds_keeps H _ _ _ _ _ _ asked
      subst keep
      cases once with
      | false =>
        simp only [Bool.false_eq_true, if_false, pure_ok, Except.ok.injEq] at reading
        subst reading
        cases is with
        | true =>
          simp only [if_true] at walked
          obtain ⟨_, v, marked, walked⟩ := then_ok walked
          obtain ⟨_, rfl⟩ := pure_state walked
          have post := use_post H _ _ _ _ _ marked
          have same := post.1
          refine fine_goes (fun n bn ns => ?_) (fun n bn => by unfold Bound at bn ⊢; rw [same]; exact bn)
          exact inv n (by unfold Bound at bn ⊢; rw [same] at bn; exact bn) (fun a => ns (post.2.1 n a))
        | false =>
          simp only [Bool.false_eq_true, if_false] at walked
          obtain ⟨_, rfl⟩ := pure_state walked
          exact fine_goes inv (grows_refl _)
      | true =>
        simp only [if_true] at reading
        unfold «claims».«isOnce» at told
        cases kind with
        | «TCon» constructor args =>
          simp only [bind_pure, pure_bind, pure_ok] at told
          have : constructor = text "once" := by simpa using told
          subst this
          have := (holds_once H _ _ _ _ _ _ asked).1
          subst this
          simp only [if_true] at walked
          obtain ⟨_, v, marked, walked⟩ := then_ok walked
          obtain ⟨_, rfl⟩ := pure_state walked
          exact used H _ _ _ _ _ marked _ _ _ reading inv
        | _ => simp [pure_ok] at told
    | «TResume» argument =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, s2, marked, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      obtain ⟨o, first, run⟩ := (bind_ok _ _ _).mp run
      have part := option_fine H walk argument (fun z hz => expr_fine H z) _ _ _ _ _ _ two first inv
      refine then_fine part (by stays run o) (fun now e within => ?_)
      rw [e] at run; simp only [bind_pure, pure_bind] at run
      exact used H _ _ _ _ _ marked _ _ _ run within
    | «TResumeValue» _ =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, marked, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact used H _ _ _ _ _ marked _ _ _ run inv
    | «TClosureCall» f xs z w =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, s2, three, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact run_exprs H walk (f :: xs) (fun z hz => expr_fine H z) _ _ _ _ _ _
        (.cons two (by simpa using exprs_walked H walk xs 0 _ _ three)) run inv
    | «TIndex» x y =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, s2, three, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact run_exprs H walk [x, y] (fun z hz => expr_fine H z) _ _ _ _ _ _ (.cons two (.cons three (.nil _))) run inv
    | «TBinary» op x y kd =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, s2, three, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact run_exprs H walk [x, y] (fun z hz => expr_fine H z) _ _ _ _ _ _ (.cons two (.cons three (.nil _))) run inv
    | «TListValue» items =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      rw [itemExpr_is, map_is, ok_pure_bind] at run
      exact run_exprs H walk (items.map itemValue) (fun z hz => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hz
        exact expr_fine H (itemValue f)) _ _ _ _ _ _ (by simpa using items_walked H walk items 0 _ _ two) run inv
    | «TRecordValue» spread values names =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, s2, three, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      obtain ⟨o, first, run⟩ := (bind_ok _ _ _).mp run
      have part := option_fine H walk spread (fun z hz => expr_fine H z) _ _ _ _ _ _ two first inv
      refine then_fine part (by stays run o) (fun now e within => ?_)
      rw [e] at run; try simp only [bind_pure, pure_bind] at run
      rw [fieldExpr_is, map_is, ok_pure_bind] at run
      exact run_exprs H walk (values.map fieldValue) (fun z hz => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hz
        exact expr_fine H (fieldValue f)) _ _ _ _ _ _ (by simpa using fields_walked H walk values 0 _ _ three) run within
    | «TMatch» subject arms =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, s2, three, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      obtain ⟨o, first, run⟩ := (bind_ok _ _ _).mp run
      have part := expr_fine H subject walk _ _ _ _ _ _ two first inv
      refine then_fine part (by stays run o) (fun now e within => ?_)
      rw [e] at run; try simp only [bind_pure, pure_bind] at run
      exact match_fine H walk arms (fun a p b m => body_fine H b) _ _ _ _ _ _ three run within
    | «TChoose» condition yes no =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      obtain ⟨_, s1, two, walked⟩ := then_ok walked
      obtain ⟨_, s2, both, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      obtain ⟨o, first, run⟩ := (bind_ok _ _ _).mp run
      have part := expr_fine H condition walk _ _ _ _ _ _ two first inv
      refine then_fine part (by stays run o) (fun now e within => ?_)
      rw [e] at run; try simp only [bind_pure, pure_bind] at run
      obtain ⟨chosen, _, run⟩ := (bind_ok _ _ _).mp run
      try simp only [bind_pure, pure_bind] at run
      have side : ∃ next, «claims».«runExpr» yes now ch next = some (.ok r) ∨
          «claims».«runExpr» no now ch next = some (.ok r) := by
        split at run
        · obtain ⟨next, _, run⟩ := (bind_ok _ _ _).mp run
          exact ⟨next, .inl run⟩
        · obtain ⟨next, _, run⟩ := (bind_ok _ _ _).mp run
          exact ⟨next, .inr run⟩
      obtain ⟨next, side⟩ := side
      exact either_fine H walk yes no (expr_fine H yes) (expr_fine H no) _ _ both _ _ _ _ within side
    | «TDirect» id typeArgs xs z w =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      cases typeArgs with
      | cons first rest =>
        have nonempty : (Trellis.length (first :: rest) == 0) = false := by
          simp [Trellis.length]
          omega
        simp [nonempty, pure_ok] at run
        subst run; exact fine_stopped _ _
      | nil =>
        have empty : (Trellis.length ([] : List «shapes».«Type») == 0) = true := rfl
        simp only [empty, if_true] at run
        obtain ⟨_, s1, two, walked⟩ := then_ok walked
        have same : t = s1 := by
          by_cases spawn : (id == text "standard/task.started") = true
          · simp only [spawn, if_true] at walked
            obtain ⟨_, _, missing, _⟩ := then_ok walked
            have := (index_ok _ _ _ (lift_eq missing)).2
            simp at this
          · simp only [spawn, Bool.false_eq_true, if_false, silent, pure_bind, bind_pure] at walked
            exact (pure_state walked).2
        subst same
        exact run_exprs H walk xs (fun z hz => expr_fine H z) _ _ _ _ _ _ (by simpa using exprs_walked H walk xs 0 _ _ two) run inv
    | «TFunctionRef» id typeArgs =>
      rw [shape] at walked run
      try simp only [bind_pure, pure_bind] at walked run
      rw [«claims».«runNode».eq_def] at run
      try simp only [bind_pure, pure_bind] at run
      cases typeArgs with
      | cons first rest =>
        have nonempty : (Trellis.length (first :: rest) == 0) = false := by
          simp [Trellis.length]
          omega
        simp [nonempty, pure_ok] at run
        subst run; exact fine_stopped _ _
      | nil =>
        have empty : (Trellis.length ([] : List «shapes».«Type») == 0) = true := rfl
        simp only [empty, if_true, pure_ok, Except.ok.injEq] at run
        subst run
        simp only [silent, pure_bind, bind_pure, pure_run] at walked
        cases walked
        exact fine_goes inv (grows_refl _)
termination_by x => sizeOf x
decreasing_by
  all_goals try subst shape
  all_goals try subst hz
  all_goals simp_wf
  all_goals try have := List.sizeOf_lt_of_mem hz
  all_goals try have := List.sizeOf_lt_of_mem hf
  all_goals try have := List.sizeOf_lt_of_mem m
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl)
  all_goals try have := field_smaller f
  all_goals try have := item_smaller f
  all_goals try simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, «typed».«TArm».«TArm».sizeOf_spec] at *
  all_goals omega

theorem body_fine (H : Handlers σ ε) : (x : TB) → BodyFine H x
  | .«TExprBody» value => by
    intro walk s t S ch k r walked run inv
    rw [«linear».«walkBody».eq_def] at walked
    rw [«claims».«runBody».eq_def] at run
    simp only [bind_pure, pure_bind] at walked run
    obtain ⟨_, s1, one, walked⟩ := then_ok walked
    obtain ⟨_, rfl⟩ := pure_state walked
    exact expr_fine H value walk _ _ _ _ _ _ one run inv
  | .«TBlockBody» code => by
    intro walk s t S ch k r walked run inv
    rw [«linear».«walkBody».eq_def] at walked
    rw [«claims».«runBody».eq_def] at run
    simp only [bind_pure, pure_bind] at walked run
    obtain ⟨_, s1, one, walked⟩ := then_ok walked
    obtain ⟨_, rfl⟩ := pure_state walked
    exact block_fine H code walk _ _ _ _ _ _ one run inv
termination_by x => sizeOf x

theorem block_fine (H : Handlers σ ε) : (code : «typed».«TBlock») →
    ∀ (walk : W) (s t : σ) (S : List Text) (ch : List Int) (k : Int) (r : Run),
      («linear».«block» H.flow H.types H.abort walk code : E σ ε Unit) s = some (.ok (), t) →
      «claims».«runBlock» code S ch k = some (.ok r) → Held S (H.view s) → Fine r.«end» (H.view s) (H.view t)
  | .«TBlock» line statements returns => by
    intro walk s t S ch k r walked run inv
    rw [«linear».«block».eq_def] at walked
    rw [«claims».«runBlock».eq_def] at run
    simp only [bind_pure, pure_bind] at walked run
    obtain ⟨_, s1, one, walked⟩ := then_ok walked
    obtain ⟨_, rfl⟩ := pure_state walked
    obtain ⟨o, first, run⟩ := (bind_ok _ _ _).mp run
    have part := statements_fine H walk statements (fun x hx => stmt_fine H x) 0 _ _ _ _ _ _ one first inv
    cases e : o.«end» with
    | «Goes» now =>
      rw [e] at run; simp only [bind_pure, pure_bind] at run
      cases returns
      · simp only [Bool.false_eq_true, if_false, pure_ok, Except.ok.injEq] at run; subst run; exact part
      · simp only [if_true, pure_ok, Except.ok.injEq] at run; subst run; exact fine_stopped _ _
    | «Left» => rw [e] at run; simp only [pure_ok, Except.ok.injEq] at run; subst run; exact part
    | «Stopped» => rw [e] at run; simp only [pure_ok, Except.ok.injEq] at run; subst run; exact part
    | «Barred» => exact absurd e part.1
termination_by x => sizeOf x
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hx; omega

theorem stmt_fine (H : Handlers σ ε) : (one : TS) →
    ∀ (walk : W) (s t : σ) (S : List Text) (ch : List Int) (k : Int) (r : Run),
      («linear».«statement» H.flow H.types H.abort walk one : E σ ε Unit) s = some (.ok (), t) →
      «claims».«runStatement» one S ch k = some (.ok r) → Held S (H.view s) → Fine r.«end» (H.view s) (H.view t) := fun one => by
  intro walk s t S ch k r walked run inv
  rw [«linear».«statement».eq_def] at walked
  rw [«claims».«runStatement».eq_def] at run
  match shape : one with
  | .«TTry» line tried clauses names =>
    simp only [bind_pure, pure_bind] at walked run
    obtain ⟨_, s1, block, walked⟩ := then_ok walked
    obtain ⟨_, s2, clause, walked⟩ := then_ok walked
    obtain ⟨_, rfl⟩ := pure_state walked
    have walkedAll := handlers_walked H walk clauses 0 _ _ clause
    rw [walkedAll.1]
    refine try_fine walk tried clauses S ch k r _ _ (fun c member j o ran => ?_)
      (fun j o ran => block_fine H tried walk _ _ _ _ _ _ block ran inv) run
    obtain ⟨u, v, body, held⟩ := walkedAll.2 c (by simpa using member)
    exact (body_fine H (clauseBody c) walk _ _ _ _ _ _ body ran held).1
  | .«TExprStmt» line value =>
    simp only [bind_pure, pure_bind] at walked run
    obtain ⟨spawn, s1, asked, walked⟩ := then_ok walked
    have keep := lift_state asked
    subst keep
    cases spawn
    · simp only [Bool.false_eq_true, if_false, pure_bind] at walked
      obtain ⟨_, s2, two, walked⟩ := then_ok walked
      obtain ⟨_, rfl⟩ := pure_state walked
      exact expr_fine H value walk _ _ _ _ _ _ two run inv
    · simp only [if_true] at walked
      obtain ⟨_, _, stopped, _⟩ := then_ok walked
      exact absurd stopped (stops H _ _ _ _ _ _)
  | .«TReturn» line value =>
    simp only [bind_pure, pure_bind] at walked run
    obtain ⟨_, s1, two, walked⟩ := then_ok walked
    obtain ⟨_, rfl⟩ := pure_state walked
    obtain ⟨o, first, run⟩ := (bind_ok _ _ _).mp run
    have part := option_fine H walk value (fun x hx => expr_fine H x) _ _ _ _ _ _ two first inv
    refine then_fine part (by stays run o) (fun now e _ => ?_)
    rw [e] at run; simp only [pure_ok, Except.ok.injEq] at run
    subst run; exact fine_left _ _
  | .«TLet» line name value isMutable assigns =>
    simp only [bind_pure, pure_bind] at walked run
    obtain ⟨_, s1, two, walked⟩ := then_ok walked
    have put : («linear».«bind» H.flow name : E σ ε Unit) s1 = some (.ok (), t) := by
      cases isMutable <;> cases assigns <;>
        simp only [Bool.false_eq_true, if_false, if_true] at walked <;>
        first
          | exact checked_bind H walk _ _ _ _ _ _ walked
          | (obtain ⟨_, s3, put, walked⟩ := then_ok walked
             obtain ⟨_, rfl⟩ := pure_state walked
             exact put)
    obtain ⟨o, first, run⟩ := (bind_ok _ _ _).mp run
    have part := expr_fine H value walk _ _ _ _ _ _ two first inv
    refine then_fine part (by stays run o) (fun now e within => ?_)
    rw [e] at run; try simp only [bind_pure, pure_bind] at run
    obtain ⟨left, forgot, run⟩ := (bind_ok _ _ _).mp run
    have is := (pure_ok _ _).mp run
    cases is
    have named := bound_anew H name _ _ put now left forgot within
    exact fine_goes named.1 named.2
  | .«TIf» line condition yes otherwise =>
    simp only [bind_pure, pure_bind] at walked run
    obtain ⟨_, s1, two, walked⟩ := then_ok walked
    obtain ⟨_, s2, cond, walked⟩ := then_ok walked
    obtain ⟨_, rfl⟩ := pure_state walked
    obtain ⟨o, first, run⟩ := (bind_ok _ _ _).mp run
    have part := expr_fine H condition walk _ _ _ _ _ _ two first inv
    refine then_fine part (by stays run o) (fun now e within => ?_)
    rw [e] at run; try simp only [bind_pure, pure_bind] at run
    obtain ⟨chosen, _, run⟩ := (bind_ok _ _ _).mp run
    try simp only [bind_pure, pure_bind] at run
    have side : ∃ next, «claims».«runBlock» yes now ch next = some (.ok r) ∨
        «claims».«runElse» otherwise now ch next = some (.ok r) := by
      split at run
      · obtain ⟨next, _, run⟩ := (bind_ok _ _ _).mp run
        exact ⟨next, .inl run⟩
      · obtain ⟨next, _, run⟩ := (bind_ok _ _ _).mp run
        exact ⟨next, .inr run⟩
    obtain ⟨next, side⟩ := side
    refine conditional_fine H walk yes otherwise _ _ cond _ _ _ _ within
      (fun u v w run inv => block_fine H yes walk _ _ _ _ _ _ w run inv) (fun u v w run inv => ?_) side
    unfold elseWalk at w
    rw [«claims».«runElse».eq_def] at run
    cases else_ : otherwise with
    | «TNoElse» =>
      rw [else_] at w run
      simp only [bind_pure, pure_bind, pure_ok, Except.ok.injEq] at run
      obtain ⟨_, rfl⟩ := pure_state w
      subst run; exact fine_goes inv (grows_refl _)
    | «TElseIf» nested =>
      rw [else_] at w run
      simp only [bind_pure, pure_bind] at run
      exact stmt_fine H nested walk _ _ _ _ _ _ w run inv
    | «TElseBlock» code =>
      rw [else_] at w run
      simp only [bind_pure, pure_bind] at run
      exact block_fine H code walk _ _ _ _ _ _ w run inv
termination_by x => sizeOf x
decreasing_by
  all_goals try subst shape
  all_goals try subst hx
  all_goals try subst else_
  all_goals try have := clauseBody_smaller c
  all_goals try have := List.sizeOf_lt_of_mem member
  all_goals simp_wf
  all_goals omega

end

theorem Proof.«claims».«onceIsReadOnce».holds : Claim.«claims».«onceIsReadOnce».holds := by
  intro world params value _ claim
  rw [«claims».«onceIsReadOnce».eq_def] at claim
  obtain ⟨found, asked, claim⟩ := (bind_ok _ _ _).mp claim
  cases found with
  | none => simp [pure_ok] at claim
  | some P =>
    obtain ⟨accepted, ran, claim⟩ := (bind_ok _ _ _).mp claim
    cases accepted with
    | false => simp [pure_ok] at claim
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, if_false] at claim
      have reads := accepted_reads world params value P ran asked
      have every : ∀ (l : Paths), (∀ p ∈ l, p ∈ P) → ∀ b : Bool,
          Trellis.all (m := M) l (fun reads_ => do pure (← «claims».«readsEachOnce» reads_ params 0)) =
            some (.ok b) → b = true := by
        intro l
        induction l with
        | nil =>
          intro _ b run
          simp [Trellis.all, pure_ok] at run
          exact run
        | cons first rest ih =>
          intro inside b run
          simp only [Trellis.all, List.allM, bind_pure] at run ih
          obtain ⟨one, checked, run⟩ := (bind_ok _ _ _).mp run
          have both := reads first (inside first (by simp))
          have := readsEachOnce_yes first params both.1 both.2 0 one checked
          subst this
          exact ih (fun p h => inside p (List.mem_cons_of_mem _ h)) b run
      have := every P (fun _ h => h) false claim
      cases this

/-- Where the claim's run of the check accepts a body, the walk of it succeeds
from names that have nothing used. -/
theorem accepted_walk (world : _) (params : List Text) (body : TB)
    (ran : «claims».«acceptedBody» world params body = some (.ok true)) :
    ∃ (walk : W) (s t : Inner),
      («linear».«walkBody» keeping.flow keeping.types keeping.abort walk body : E Inner _ Unit) s = some (.ok (), t)
      ∧ Held params (keeping.view s) := by
  unfold «claims».«acceptedBody» Trellis.run Trellis.handling at ran
  simp only [pure_bind] at ran
  cases went : («linear».«checkOnce» unfilled refusing world
      (Map.set Map.empty (text "f") («record body params».mk body params)) : E Ran Raised Unit) ((), ()) with
  | none =>
    simp only [unfilled, refusing] at went
    simp only [ExceptT.run, ExceptT.mk, bind_run, went] at ran
    cases ran
  | some q =>
    obtain ⟨r, t⟩ := q
    cases r with
    | error why =>
      simp only [unfilled, refusing] at went
      simp only [ExceptT.run, ExceptT.mk, bind_run, went, Option.bind_some] at ran
      cases why with
      | stop why => cases ran
      | raised what =>
        rcases what with impossible | what | impossible
        · exact impossible.elim
        · cases ran
        · exact impossible.elim
    | ok u =>
      unfold «linear».«checkOnce» at went
      simp only [bind_pure, pure_bind] at went
      obtain ⟨unions, s1, _, went⟩ := then_ok went
      have handled := went
      obtain ⟨u2, inner⟩ := handling_ok _ _ _ _ _ _ handled
      try simp only [pure_bind, bind_pure] at inner
      obtain ⟨_, u3, each, _⟩ := then_ok inner
      have only : (Map.set (Map.empty : Map Text («record body params» «typed».«TBody» (List Text))) (text "f")
          («record body params».mk body params)).keys = [text "f"] := rfl
      rw [only, «linear».«each».eq_def] at each
      have first : ¬ ((0 : Int) ≥ Trellis.length [text "f"]) := by decide
      have at0 : Trellis.index [text "f"] (0 : Int) = some (.ok (text "f")) := rfl
      simp only [first, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure, at0, lifted_value] at each
      obtain ⟨_, u4, one, _⟩ := then_ok each
      rw [«linear».«walkDefinition».eq_def] at one
      simp only [bind_pure, pure_bind] at one
      obtain ⟨info, u5, _, one⟩ := then_ok one
      obtain ⟨path, u6, _, one⟩ := then_ok one
      simp only [Map.get_set_self, pure_bind, bind_pure] at one
      obtain ⟨_, u7, inside, _⟩ := then_ok one
      obtain ⟨_, u, v, walking, held⟩ := function_walked keeping _ _ _ _ _ inside
      exact ⟨_, _, _, walking, held⟩

theorem Proof.«claims».«branchesReadOnce».holds : Claim.«claims».«branchesReadOnce».holds := by
  intro world params body choices _ claim
  rw [«claims».«branchesReadOnce».eq_def] at claim
  obtain ⟨accepted, ran, claim⟩ := (bind_ok _ _ _).mp claim
  cases accepted with
  | false => simp [pure_ok] at claim
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false, bind_pure, pure_bind] at claim
    obtain ⟨one, run, claim⟩ := (bind_ok _ _ _).mp claim
    obtain ⟨walk, s, t, walked, held⟩ := accepted_walk world params body ran
    have part := body_fine keeping body walk s t params choices 0 one walked run held
    cases e : one.«end» with
    | «Barred» => exact part.1 e
    | _ => rw [e] at claim; simp [pure_ok] at claim
