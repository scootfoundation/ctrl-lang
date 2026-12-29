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
        rw [pure_run] at run
        cases run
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
abbrev Inner := Ran × (Names × (Done × Unit))

/-- The handlers the claim gives. -/
def unfilled : «types».«Types».Ops Ran Raised :=
  { «newVar» := (fun _ => do return (0 : Int)), «variables» := (fun _ => do return (0 : Int)),
    «variable» := (fun _ => do return («record allowed bound».mk ([] : List Text) (none : Option «shapes».«Type»))),
    «setVariable» := (fun _ _ => do return ()), «newMeta» := (fun _ => do return (0 : Int)),
    «meta» := (fun _ => do return []), «setMeta» := (fun _ _ => do return ()) }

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
        return ()) }
  types := unfilled.via Trellis.widen
  abort := refusing.via Trellis.widen
  view := fun s => s.2.1
  names := fun _ => rfl
  setNames := fun n s => ⟨(s.1, (n, s.2.2)), rfl, rfl⟩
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
