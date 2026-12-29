import Model
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Trellis

abbrev TE := «typed».«TExpr»
abbrev Value := «claims».«Value»
abbrev Named := «record name value» Text Value
abbrev Field := «shapes».«Field»
abbrev Plan := «record effects params records result types» «shapes».«Effects» (List Text)
  (List (Option (List Field))) «shapes».«Type» (List «shapes».«Type»)

/-! Steps of a run. -/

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

theorem lifted {σ ε α β : Type} {x : M α} {a : α} (hx : x = some (Except.ok a)) (f : α → E σ ε β) :
    (liftM x : E σ ε α) >>= f = f a := by
  subst hx
  funext s
  rw [bind_run, lift_run]
  rfl

theorem index_of {α : Type} (list : List α) (n : Nat) (v : α) (h : list[n]? = some v) :
    Trellis.index list (n : Int) = some (.ok v) := by
  unfold Trellis.index
  have : ¬ (n : Int) < 0 := by omega
  simp [this, h]
  rfl

theorem index_ok {α : Type} (list : List α) (at' : Int) (v : α) (h : Trellis.index list at' = some (.ok v)) :
    0 ≤ at' ∧ list[at'.toNat]? = some v := by
  unfold Trellis.index at h
  split at h
  · exact absurd h nofun
  · split at h
    · rw [pure_ok] at h; subst h; exact ⟨by omega, ‹_›⟩
    · exact absurd h nofun

theorem add_ok (a b c : Int) (h : Trellis.add a b = some (.ok c)) : c = a + b := by
  unfold Trellis.add Trellis.checked at h
  split at h
  · rw [pure_ok] at h; omega
  · exact absurd h nofun

theorem low {α : Type} (list : List α) (n : Nat) (h : n < list.length) : ¬ (n : Int) ≥ Trellis.length list := by
  unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega

theorem high {α : Type} (list : List α) (n : Nat) (h : list.length ≤ n) : (n : Int) ≥ Trellis.length list := by
  unfold Trellis.length; simp only [Int.ofNat_eq_natCast]; omega

/-! Values that compare as the same are the same, and one is the same as itself. -/

theorem same_values (v : Value) : ∀ w b, «claims».«sameValue» v w = some (.ok b) → (v = w → b = true) ∧ (b = true → v = w) := by
  induction n : sizeOf v using Nat.strongRecOn generalizing v with
  | _ size ih =>
    subst n
    intro w b h
    rw [«claims».«sameValue».eq_def] at h
    cases v with
    | «Atom» text =>
      cases w with
      | «Atom» found =>
        simp [pure_ok] at h
        subst h
        exact ⟨fun e => by cases e; simp, fun e => by simp at e; rw [e]⟩
      | «Group» _ =>
        simp [pure_ok] at h
        subst h
        exact ⟨(fun e => nomatch e), (fun e => nomatch e)⟩
    | «Group» items =>
      cases w with
      | «Atom» _ =>
        simp [pure_ok] at h
        subst h
        exact ⟨(fun e => nomatch e), (fun e => nomatch e)⟩
      | «Group» found =>
        have all : ∀ (left n : Nat) (c : Bool), items.length - n = left → items.length = found.length →
            «claims».«sameValues» items found n = some (.ok c) →
            (items.drop n = found.drop n → c = true) ∧ (c = true → items.drop n = found.drop n) := by
          intro left
          induction left with
          | zero =>
            intro n c count lengths h
            rw [«claims».«sameValues».eq_def] at h
            simp [high items n (by omega), pure_ok] at h
            subst h
            exact ⟨fun _ => rfl, fun _ => by rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]⟩
          | succ k more =>
            intro n c count lengths h
            have small : n < items.length := by omega
            have small' : n < found.length := by omega
            have one : items[n]? = some items[n] := List.getElem?_eq_getElem small
            have other : found[n]? = some found[n] := List.getElem?_eq_getElem small'
            rw [«claims».«sameValues».eq_def] at h
            simp only [low items n small, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
              index_of _ _ _ one, index_of _ _ _ other, ok_bind] at h
            obtain ⟨here, hh, h⟩ := (bind_ok _ _ _).mp h
            have smaller : sizeOf items[n] < sizeOf (claims.Value.Group items) := by
              have := List.sizeOf_lt_of_mem (List.getElem_mem small)
              simp; omega
            have head := ih _ smaller items[n] rfl found[n] here hh
            rw [List.drop_eq_getElem_cons small, List.drop_eq_getElem_cons small']
            cases here with
            | false =>
              simp [pure_ok] at h
              subst h
              exact ⟨fun e => (head.1 (List.cons.inj e).1), fun e => nomatch e⟩
            | true =>
              simp only [if_true, bind_pure, pure_bind] at h
              obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
              have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
              subst this
              have tail := more (n + 1) c (by omega) lengths h
              have eq := head.2 rfl
              exact ⟨fun e => tail.1 (List.cons.inj e).2, fun e => by rw [eq, tail.2 e]⟩
        simp only [bind_pure, pure_bind] at h
        by_cases lengths : items.length = found.length
        · have : (Trellis.length items == Trellis.length found) = true := by
            unfold Trellis.length; simp [lengths]
          simp only [this, if_true, bind_pure, pure_bind] at h
          have := all _ 0 b rfl lengths h
          simp only [List.drop_zero] at this
          exact ⟨fun e => this.1 (by cases e; rfl), fun e => by rw [this.2 e]⟩
        · have : (Trellis.length items == Trellis.length found) = false := by
            unfold Trellis.length; simp; omega
          simp [this, pure_ok] at h
          subst h
          exact ⟨fun e => absurd (congrArg List.length (claims.Value.Group.inj e)) lengths, fun e => nomatch e⟩

/-! What the claim's `valueOf` gives for what `redirected` passes. -/

abbrev loc (line : Int) (kind : «shapes».«Type») (name : Text) : TE :=
  .«TExpr» line kind none (.«TLocal» name)

/-- `name` holds `value`. -/
def Looks (env : List Named) (name : Text) (value : Value) : Prop :=
  ∃ at', Trellis.sub (Trellis.length env) 1 = some (.ok at') ∧
    «claims».«lookUp» env name at' = some (.ok (some value))

/-- Each expression works out to the value beside it. -/
inductive Vals (env : List Named) : List TE → List Value → Prop
  | nil : Vals env [] []
  | cons {e v es vs} : «claims».«valueOf» e env = some (.ok (some v)) → Vals env es vs →
      Vals env (e :: es) (v :: vs)

theorem Vals.append {env es vs es' vs'} (a : Vals env es vs) (b : Vals env es' vs') :
    Vals env (es ++ es') (vs ++ vs') := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

theorem Vals.length {env es vs} (a : Vals env es vs) : es.length = vs.length := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem value_local (env : List Named) (line : Int) (kind : «shapes».«Type») (name : Text) (w : Value)
    (h : Looks env name w) : «claims».«valueOf» (loc line kind name) env = some (.ok (some w)) := by
  obtain ⟨at', sub, found⟩ := h
  rw [«claims».«valueOf».eq_def]
  simp only [sub, ok_bind, bind_pure, pure_bind]
  exact found

theorem value_field (env : List Named) (line : Int) (kind : «shapes».«Type») (whole : TE)
    (items : List Value) (n : Nat) (x : Value) (there : items[n]? = some x)
    (h : «claims».«valueOf» whole env = some (.ok (some (.«Group» items)))) :
    «claims».«valueOf» (.«TExpr» line kind none (.«TField» whole n)) env = some (.ok (some x)) := by
  have small : n < items.length := (List.getElem?_eq_some_iff.mp there).1
  have c1 : (Decidable.decide ((n : Int) ≥ 0)) = true := by simp
  have c2 : (Decidable.decide ((n : Int) < Trellis.length items)) = true := by
    unfold Trellis.length; simp only [Int.ofNat_eq_natCast, decide_eq_true_eq]; omega
  rw [«claims».«valueOf».eq_def]
  simp only [h, ok_bind, c1, c2, if_true, bind_pure, pure_bind, index_of _ _ _ there]
  rfl

/-! The names a caller holds a record's fields under. -/

theorem named_values (name : Text) (fields : List Field) (items : List Value) (env : List Named)
    (lengths : items.length = fields.length) (line : Int) (n : Nat)
    (h : «claims».«named» name fields items env n = some (.ok true)) :
    Vals env ((fields.drop n).map (fun | .«Field» own kind => loc line kind (name ++ text "." ++ own)))
      (items.drop n) := by
  induction k : fields.length - n generalizing n with
  | zero =>
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    exact .nil
  | succ k more =>
    have small : n < fields.length := by omega
    have small' : n < items.length := by omega
    have one : fields[n]? = some fields[n] := List.getElem?_eq_getElem small
    have other : items[n]? = some items[n] := List.getElem?_eq_getElem small'
    rw [List.drop_eq_getElem_cons small, List.drop_eq_getElem_cons small']
    rw [«claims».«named».eq_def] at h
    simp only [low fields n small, low items n small', decide_false, Bool.false_eq_true, if_false, pure_bind,
      bind_pure, index_of _ _ _ one, ok_bind] at h
    revert h
    obtain ⟨own, kind⟩ := fields[n]
    intro h
    dsimp only at h
    obtain ⟨at', sub, h⟩ := (bind_ok _ _ _).mp h
    obtain ⟨found, looked, h⟩ := (bind_ok _ _ _).mp h
    cases found with
    | none => simp [pure_ok] at h
    | some found =>
      simp only [index_of _ _ _ other, ok_bind, bind_pure, pure_bind] at h
      obtain ⟨same, compared, after⟩ := (bind_ok _ _ _).mp h
      cases same with
      | false => simp [pure_ok] at after
      | true =>
        simp only [if_true, bind_pure, pure_bind] at after
        obtain ⟨next, add, rest⟩ := (bind_ok _ _ _).mp after
        have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
        subst this
        have eq := (same_values _ _ _ compared).2 rfl
        rw [eq] at looked
        exact .cons (value_local _ _ _ _ _ ⟨at', sub, looked⟩) (more (n + 1) rest (by omega))

theorem read_values (env : List Named) (whole : TE) (fields : List Field) (items : List Value)
    (lengths : items.length = fields.length)
    (held : «claims».«valueOf» whole env = some (.ok (some (.«Group» items)))) (n : Nat) (r : List TE)
    (h : «unpack».«readFields» whole fields n = some (.ok r)) : Vals env r (items.drop n) := by
  induction k : fields.length - n generalizing n r with
  | zero =>
    rw [«unpack».«readFields».eq_def] at h
    simp [high fields n (by omega), pure_ok] at h
    subst h
    rw [List.drop_of_length_le (by omega)]
    exact .nil
  | succ k more =>
    have small : n < fields.length := by omega
    have small' : n < items.length := by omega
    have one : fields[n]? = some fields[n] := List.getElem?_eq_getElem small
    have other : items[n]? = some items[n] := List.getElem?_eq_getElem small'
    rw [List.drop_eq_getElem_cons small']
    rw [«unpack».«readFields».eq_def] at h
    simp only [low fields n small, decide_false, Bool.false_eq_true, if_false, pure_bind,
      bind_pure, index_of _ _ _ one, ok_bind] at h
    revert h
    obtain ⟨own, kind⟩ := fields[n]
    obtain ⟨line, k', c, node⟩ := whole
    intro h
    dsimp only at h
    obtain ⟨next, add, h⟩ := (bind_ok _ _ _).mp h
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
    subst this
    obtain ⟨rest, tail, h⟩ := (bind_ok _ _ _).mp h
    rw [pure_ok] at h
    subst h
    exact .cons (value_field _ _ _ _ _ _ _ other held) (more (n + 1) rest tail (by omega))


/-! What `redirected` does with arguments that are names. -/

section
variable {σ ε : Type} (h : «types».«Types».Ops σ ε)

theorem constant_loc (line : Int) (kind : «shapes».«Type») (name : Text) :
    «unpack».«isConstant» h (loc line kind name) = pure false := by
  rw [«unpack».«isConstant».eq_def]

theorem named_locs (plan : Plan) (line : Int) (kind : «shapes».«Type») (given : List Text) (n : Nat)
    (s t : σ) (r : List TE)
    (run : «unpack».«named» h plan (given.map (loc line kind)) n s = some (.ok r, t)) :
    r = (given.map (loc line kind)).drop n := by
  induction k : given.length - n generalizing n r s t with
  | zero =>
    rw [«unpack».«named».eq_def] at run
    simp only [high (given.map (loc line kind)) n (by simp; omega), decide_true, if_true, pure_bind,
      bind_pure] at run
    cases pure_eq run
    try rw [List.drop_of_length_le (by simp; omega)]
  | succ k more =>
    have small : n < (given.map (loc line kind)).length := by simp; omega
    have there : (given.map (loc line kind))[n]? = some (loc line kind given[n]) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
    rw [List.drop_eq_getElem_cons small]
    rw [«unpack».«named».eq_def] at run
    simp only [low _ n small, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure] at run
    have idx := index_of _ _ _ there
    obtain ⟨record, _, _, run⟩ := then_ok run
    obtain ⟨some_, _, _, run⟩ := then_ok run
    simp only [lifted idx, constant_loc, pure_bind, Bool.not_false, if_true, ite_self] at run
    obtain ⟨next, w, add, tail⟩ := then_ok run
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ (lift_eq add); omega
    subst this
    obtain ⟨rest, v, inner, done⟩ := then_ok tail
    cases pure_eq done
    have := more (n + 1) _ _ _ inner (by omega)
    subst this
    rw [List.getElem_map]
    rfl

theorem walk_loc (chosen : Trellis.Map Text Plan) (split : Trellis.Map Text (List Field)) (line : Int)
    (kind : «shapes».«Type») (name : Text) (s t : σ) (r : TE)
    (run : «unpack».«walk» (loc line kind name)
      (fun e => «unpack».«redirected» h chosen split e) s = some (.ok r, t)) :
    r = loc line kind name := by
  rw [«unpack».«walk».eq_def] at run
  simp only [pure_bind, bind_pure] at run
  obtain ⟨changed, u, redirect, run⟩ := then_ok run
  rw [«unpack».«redirected».eq_def] at redirect
  simp only [pure_bind, bind_pure] at redirect
  cases pure_eq redirect
  dsimp only at run
  obtain ⟨node, v, walked, run⟩ := then_ok run
  rw [«unpack».«walkNode».eq_def] at walked
  simp only [pure_bind, bind_pure] at walked
  cases pure_eq walked
  cases pure_eq run
  rfl

theorem local_loc (line : Int) (kind : «shapes».«Type») (name : Text) :
    «unpack».«localName» (loc line kind name) = some (.ok name) := by
  rw [«unpack».«localName».eq_def]
  rfl

theorem map_is {α β : Type} (f : α → M β) (g : α → β) (same : ∀ a, f a = pure (g a)) (list : List α) :
    Trellis.map (m := M) list f = pure (list.map g) := by
  unfold Trellis.map
  induction list with
  | nil => rw [List.mapM_nil]; rfl
  | cons a rest ih => rw [List.mapM_cons, same a, ih]; rfl

theorem named_is (line : Int) (kind : «shapes».«Type») (name : Text) (fields : List Field) :
    «unpack».«namedFields» (loc line kind name) name fields =
      pure (fields.map (fun | .«Field» own k => loc line k (name ++ text "." ++ own))) := by
  rw [«unpack».«namedFields».eq_def]
  simp only [bind_pure, pure_bind]
  refine map_is _ _ (fun f => ?_) fields
  cases f
  rfl

theorem no_constants (plan : Plan) (line : Int) (kind : «shapes».«Type») (given : List Text) (n : Nat)
    (s t : σ) (r : List «typed».«TFieldValue»)
    (run : «unpack».«heldConstants» h plan (given.map (loc line kind)) n s = some (.ok r, t)) : r = [] := by
  induction k : given.length - n generalizing n r s t with
  | zero =>
    rw [«unpack».«heldConstants».eq_def] at run
    simp only [high (given.map (loc line kind)) n (by simp; omega), decide_true, if_true, pure_bind,
      bind_pure] at run
    exact (pure_eq run).symm
  | succ k more =>
    have small : n < (given.map (loc line kind)).length := by simp; omega
    have there : (given.map (loc line kind))[n]? = some (loc line kind given[n]) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
    have idx := index_of _ _ _ there
    rw [«unpack».«heldConstants».eq_def] at run
    simp only [low _ n small, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure] at run
    obtain ⟨next, w, add, run⟩ := then_ok run
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ (lift_eq add); omega
    subst this
    obtain ⟨rest, v, inner, run⟩ := then_ok run
    cases more (n + 1) _ _ _ inner (by omega)
    obtain ⟨record, _, _, run⟩ := then_ok run
    obtain ⟨some_, _, _, run⟩ := then_ok run
    simp only [lifted idx, constant_loc, pure_bind, Bool.not_false, if_true, ite_self] at run
    exact (pure_eq run).symm

theorem spread (chosen : Trellis.Map Text Plan) (split : Trellis.Map Text (List Field)) (plan : Plan)
    (line : Int) (kind : «shapes».«Type») (given : List Text) (env : List Named)
    (same : plan.«records».length = given.length) (n : Nat) (s t : σ) (r : List TE) (w : List Value)
    (run : «unpack».«spreadArgs» h chosen split plan (given.map (loc line kind)) n s = some (.ok r, t))
    (wanted : «claims».«expected» plan.«records» given env n = some (.ok (some w)))
    (held : «claims».«underNames» plan.«records» split given env n = some (.ok true)) :
    Vals env r w := by
  induction k : given.length - n generalizing n s t r w with
  | zero =>
    rw [«unpack».«spreadArgs».eq_def] at run
    simp only [high (given.map (loc line kind)) n (by simp; omega), decide_true, if_true, pure_bind,
      bind_pure] at run
    cases pure_eq run
    rw [«claims».«expected».eq_def] at wanted
    simp [high given n (by omega), pure_ok] at wanted
    subst wanted
    exact .nil
  | succ k more =>
    have small : n < given.length := by omega
    have small' : n < plan.«records».length := by omega
    have small'' : n < (given.map (loc line kind)).length := by simp; omega
    have there : (given.map (loc line kind))[n]? = some (loc line kind given[n]) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem small]; rfl
    have idx := index_of _ _ _ there
    have name := index_of given n _ (List.getElem?_eq_getElem small)
    have record := index_of plan.«records» n _ (List.getElem?_eq_getElem small')
    rw [«unpack».«spreadArgs».eq_def] at run
    simp only [low _ n small'', decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure] at run
    simp only [lifted record] at run
    rw [«claims».«expected».eq_def] at wanted
    simp only [low given n small, low plan.«records» n small', decide_false, Bool.false_eq_true, if_false,
      pure_bind, bind_pure, name, record, ok_bind] at wanted
    rw [«claims».«underNames».eq_def] at held
    simp only [low given n small, low plan.«records» n small', decide_false, Bool.false_eq_true, if_false,
      pure_bind, bind_pure, name, record, ok_bind] at held
    obtain ⟨own, u, mine, run⟩ := then_ok run
    obtain ⟨next, v, add, tail⟩ := then_ok run
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ (lift_eq add); omega
    subst this
    obtain ⟨others, v', inner, done⟩ := then_ok tail
    cases pure_eq done
    obtain ⟨at', sub, wanted⟩ := (bind_ok _ _ _).mp wanted
    obtain ⟨found, looked, wanted⟩ := (bind_ok _ _ _).mp wanted
    cases found with
    | none => simp [pure_ok] at wanted
    | some value =>
      obtain ⟨next, add', wanted⟩ := (bind_ok _ _ _).mp wanted
      have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add'; omega
      subst this
      obtain ⟨later, after, wanted⟩ := (bind_ok _ _ _).mp wanted
      cases later with
      | none => simp [pure_ok] at wanted
      | some later =>
        obtain ⟨here, mineHeld, held⟩ := (bind_ok _ _ _).mp held
        cases here with
        | false => simp [pure_ok] at held
        | true =>
          simp only [if_true, bind_pure, pure_bind] at held
          obtain ⟨next, add'', held⟩ := (bind_ok _ _ _).mp held
          have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add''; omega
          subst this
          have restVals := more (n + 1) _ _ _ _ inner after held (by omega)
          have looks : Looks env given[n] value := ⟨at', sub, looked⟩
          dsimp only at wanted mineHeld
          cases record_ : plan.«records»[n] with
          | none =>
            rw [record_] at wanted mine
            simp only [lifted idx] at mine
            obtain ⟨walked, x, walk, mine⟩ := then_ok mine
            cases walk_loc h _ _ _ _ _ _ _ _ walk
            cases pure_eq mine
            rw [pure_ok] at wanted
            cases wanted
            exact .cons (value_local _ _ _ _ _ looks) restVals
          | some fields =>
            rw [record_] at wanted mine mineHeld
            cases value with
            | «Atom» _ => simp [pure_ok] at wanted
            | «Group» items =>
              dsimp only at wanted
              by_cases lengths : (Trellis.length items == Trellis.length fields) = true
              · rw [if_pos lengths, pure_ok] at wanted
                cases wanted
                have lengths : items.length = fields.length := by
                  unfold Trellis.length at lengths
                  simp at lengths
                  omega
                simp only [lifted idx, lifted (local_loc line kind given[n])] at mine
                refine Vals.append ?_ restVals
                cases held_ : split.get given[n] with
                | some val =>
                  rw [held_] at mine mineHeld
                  simp only [lifted idx, lifted (local_loc line kind given[n]), named_is] at mine
                  cases lift_eq mine
                  simp only [sub, looked, ok_bind] at mineHeld
                  have : (Trellis.length items == Trellis.length fields) = true := by
                    unfold Trellis.length; simp [lengths]
                  rw [if_pos this] at mineHeld
                  have := named_values given[n] fields items env lengths line 0 mineHeld
                  simpa using this
                | none =>
                  rw [held_] at mine
                  simp only [lifted idx] at mine
                  obtain ⟨walked, x, walk, mine⟩ := then_ok mine
                  cases walk_loc h _ _ _ _ _ _ _ _ walk
                  have := read_values env _ fields items lengths (value_local _ _ _ _ _ looks) 0 _ (lift_eq mine)
                  simpa using this
              · rw [if_neg lengths, pure_ok] at wanted
                cases wanted

end

/-! The claim. -/

theorem each_holds (env : List Named) (args : List TE) (w : List Value) (vals : Vals env args w) (n : Nat)
    (b : Bool) (run : «claims».«each» args w env n = some (.ok b)) : b = true := by
  have sameLength := vals.length
  induction k : args.length - n generalizing n b with
  | zero =>
    rw [«claims».«each».eq_def] at run
    simp [high args n (by omega), pure_ok] at run
    exact run
  | succ k more =>
    have small : n < args.length := by omega
    have small' : n < w.length := by omega
    have at_ : ∀ (es : List TE) (vs : List Value), Vals env es vs → ∀ (i : Nat) (hi : i < es.length)
        (hj : i < vs.length), «claims».«valueOf» es[i] env = some (.ok (some vs[i])) := by
      intro es vs v
      induction v with
      | nil => intro i hi; simp at hi
      | cons first _ ih =>
        intro i hi hj
        cases i with
        | zero => exact first
        | succ i => exact ih i (by simpa using hi) (by simpa using hj)
    have value := at_ args w vals n small small'
    rw [«claims».«each».eq_def] at run
    simp only [low args n small, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure,
      index_of args n _ (List.getElem?_eq_getElem small), ok_bind, value,
      index_of w n _ (List.getElem?_eq_getElem small')] at run
    obtain ⟨same, compared, run⟩ := (bind_ok _ _ _).mp run
    have := (same_values _ _ _ compared).1 rfl
    subst this
    simp only [if_true, bind_pure, pure_bind] at run
    obtain ⟨next, add, rest⟩ := (bind_ok _ _ _).mp run
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
    subst this
    exact more (n + 1) b rest (by omega)

theorem same_names (names : List Text) (n : Nat) (within : n ≤ names.length) (b : Bool)
    (run : «claims».«sameNames» names names n = some (.ok b)) : b = true := by
  induction k : names.length - n generalizing n b with
  | zero =>
    have done_ : n = names.length := by omega
    rw [«claims».«sameNames».eq_def] at run
    simp [high names n (by omega), pure_ok, Trellis.length, done_] at run
    exact run
  | succ k more =>
    have small : n < names.length := by omega
    rw [«claims».«sameNames».eq_def] at run
    have inside : (n : Int) < Trellis.length names := by unfold Trellis.length; exact Int.ofNat_lt.mpr small
    simp only [low names n small, inside, decide_true, decide_false, Bool.false_eq_true, if_true,
      if_false, pure_bind, bind_pure, index_of names n _ (List.getElem?_eq_getElem small), ok_bind,
      beq_self_eq_true] at run
    obtain ⟨next, add, rest⟩ := (bind_ok _ _ _).mp run
    have : next = ((n + 1 : Nat) : Int) := by have := add_ok _ _ _ add; omega
    subst this
    exact more (n + 1) (by omega) b rest (by omega)

theorem passes_holds (env : List Named) (line : Int) (kind : «shapes».«Type») (id : Text)
    (types : List «shapes».«Type») (args : List TE) (passed : List Text) (effects : «shapes».«Effects»)
    (w : List Value) (vals : Vals env args w) (b : Bool)
    (run : «claims».«passes» (.«TExpr» line kind none (.«TDirect» id types args passed effects)) id passed
      w env = some (.ok b)) : b = true := by
  rw [«claims».«passes».eq_def] at run
  have : (Trellis.length args == Trellis.length w) = true := by
    unfold Trellis.length; simp [vals.length]
  simp only [beq_self_eq_true, this, if_true, bind_pure, pure_bind] at run
  obtain ⟨same, compared, run⟩ := (bind_ok _ _ _).mp run
  have := same_names passed 0 (Nat.zero_le _) _ compared
  subst this
  simp only [if_true, bind_pure, pure_bind] at run
  exact each_holds env args w vals 0 b run

theorem run_false (body : E (Unit × Unit) (Empty ⊕ Empty) Bool) (final : Empty → E (Unit × Unit) Empty Bool)
    (h : Trellis.run (handling (σ := Unit) (ε := Empty) (L := Unit) (A := Empty) () body final) =
      some (.ok false)) : ∃ t, body ((), ()) = some (.ok false, t) := by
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
        | inr w => exact w.elim

theorem Proof.«claims».«redirectingPassesTheFields».holds : Claim.«claims».«redirectingPassesTheFields».holds := by
  intro chosen split line kind id typeArgs given passed effects env _ _ claim
  rw [«claims».«redirectingPassesTheFields».eq_def] at claim
  cases planned : chosen.get id with
  | none =>
    rw [planned] at claim
    simp [pure_ok] at claim
  | some plan =>
    rw [planned] at claim
    simp only [pure_bind] at claim
    by_cases count : (Trellis.length plan.«records» != Trellis.length given) = true
    · rw [if_pos count] at claim
      simp [pure_ok] at claim
    rw [if_neg count] at claim
    have same : plan.«records».length = given.length := by
      unfold Trellis.length at count
      simp at count
      omega
    obtain ⟨expected, wanted, claim⟩ := (bind_ok _ _ _).mp claim
    cases expected with
    | none => simp [pure_ok] at claim
    | some w =>
      simp only [pure_bind] at claim
      obtain ⟨held, under, claim⟩ := (bind_ok _ _ _).mp claim
      cases held with
      | false => simp [pure_ok] at claim
      | true =>
        have locals : Trellis.map (m := M) given (fun name_ => do
            pure (typed.TExpr.TExpr line kind none (typed.TNode.TLocal name_))) =
              pure (given.map (loc line kind)) := map_is _ _ (fun _ => rfl) given
        simp only [Bool.not_true, Bool.false_eq_true, if_false, locals, pure_bind] at claim
        obtain ⟨t, body⟩ := run_false _ _ claim
        obtain ⟨made, u, redirect, checked⟩ := then_ok body
        rw [«unpack».«redirected».eq_def] at redirect
        simp only [pure_bind, bind_pure, planned] at redirect
        obtain ⟨paths, _, _, redirect⟩ := then_ok redirect
        by_cases refused : (!paths) = true
        · rw [if_pos refused] at redirect
          cases pure_eq redirect
          have := pure_eq checked
          cases this
        rw [if_neg refused] at redirect
        obtain ⟨constants, _, held_, redirect⟩ := then_ok redirect
        cases no_constants _ _ _ _ _ _ _ _ _ held_
        obtain ⟨worker, _, naming, redirect⟩ := then_ok redirect
        have naming := lift_eq naming
        rw [«unpack».«worker».eq_def, pure_ok] at naming
        subst naming
        obtain ⟨renamed, _, names, redirect⟩ := then_ok redirect
        have := named_locs _ _ _ _ _ _ _ _ _ names
        simp only [List.drop_zero] at this
        subst this
        obtain ⟨spreadOut, _, spreading, redirect⟩ := then_ok redirect
        obtain ⟨whole, _, holding, redirect⟩ := then_ok redirect
        cases pure_eq redirect
        have vals := spread _ chosen split plan line kind given env same 0 _ _ _ w spreading wanted under
        have holding := lift_eq holding
        rw [«unpack».«holding».eq_def] at holding
        have none_ : (Trellis.length ([] : List «typed».«TFieldValue») == 0) = true := rfl
        simp only [none_, if_true, bind_pure, pure_bind, pure_ok] at holding
        subst holding
        exact Bool.noConfusion (passes_holds env _ _ _ _ _ _ _ _ vals false (lift_eq checked))
