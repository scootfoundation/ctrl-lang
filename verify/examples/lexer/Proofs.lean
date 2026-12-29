import Model
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Trellis

abbrev Token := «record kind line text» Text Int Text
abbrev Hole := «record back open» Text Int
abbrev S := «record at holes line tokens touching» Int (List Hole) Int (List Token) Bool

/-! Steps that give a value. -/

theorem lift_pure {σ ε α : Type} (v : α) : (liftM (pure v : M α) : E σ ε α) = pure v := rfl

theorem add_is (a b : Int) (low : -100000000000 ≤ a + b) (high : a + b ≤ 100000000000) :
    Trellis.add a b = pure (a + b) := by
  unfold Trellis.add checked
  rw [if_pos (by unfold smallest largest; omega)]

theorem sub_is (a b : Int) (low : -100000000000 ≤ a - b) (high : a - b ≤ 100000000000) :
    Trellis.sub a b = pure (a - b) := by
  unfold Trellis.sub checked
  rw [if_pos (by unfold smallest largest; omega)]

def byte (s : Text) (a : Int) : Int := if a < s.length then Int.ofNat (s.getD a.toNat 0).toNat else 0

theorem byteAt_is (s : Text) (a : Int) (low : 0 ≤ a) (high : a < s.length) :
    Trellis.byteAt s a = pure (byte s a) := by
  have small : a.toNat < s.length := by omega
  unfold Trellis.byteAt Trellis.index byte
  rw [if_neg (by omega), if_pos high, List.getElem?_eq_getElem small]
  simp [List.getD, List.getElem?_eq_getElem small]

theorem byteOr_is (s : Text) (a : Int) (low : 0 ≤ a) : «lexer».«byteOr» s a = pure (byte s a) := by
  unfold «lexer».«byteOr» Trellis.length
  by_cases high : a < s.length
  · have no : ¬ a ≥ Int.ofNat s.length := by simp only [Int.ofNat_eq_natCast]; omega
    simp [no, byteAt_is s a low high]
    intro past; exact absurd past (by omega)
  · have yes : a ≥ Int.ofNat s.length := by simp only [Int.ofNat_eq_natCast]; omega
    simp [yes, byte, high]

theorem byte_past (s : Text) (a : Int) (high : ¬ a < s.length) : byte s a = 0 := by simp [byte, high]

theorem inside_of_byte (s : Text) (a : Int) (c : Int) (h : byte s a = c) (nonzero : c ≠ 0) : a < s.length := by
  by_cases high : a < s.length
  · exact high
  · rw [byte_past s a high] at h; exact absurd h.symm nonzero

theorem slice_is (s : Text) (a b : Int) (low : 0 ≤ a) (order : a ≤ b) (high : b ≤ s.length) :
    Trellis.slice s a b = pure ((s.drop a.toNat).take (b - a).toNat) := by
  unfold Trellis.slice Trellis.length
  rw [if_pos ⟨low, order, by simpa using high⟩]

theorem isDigit_is (c : Int) : «lexer».«isDigit» c = pure (decide (48 ≤ c ∧ c ≤ 57)) := by
  unfold «lexer».«isDigit»; by_cases h : 48 ≤ c <;> simp [h]

theorem isLower_is (c : Int) : «lexer».«isLower» c = pure (decide (97 ≤ c ∧ c ≤ 122)) := by
  unfold «lexer».«isLower»; by_cases h : 97 ≤ c <;> simp [h]

theorem isUpper_is (c : Int) : «lexer».«isUpper» c = pure (decide (65 ≤ c ∧ c ≤ 90)) := by
  unfold «lexer».«isUpper»; by_cases h : 65 ≤ c <;> simp [h]

theorem isBlank_is (c : Int) : «lexer».«isBlank» c = pure (decide (c = 32 ∨ c = 9 ∨ c = 13)) := by
  unfold «lexer».«isBlank»
  by_cases a : c = 32
  · simp [a]
  by_cases b : c = 9
  · simp [b]
  by_cases d : c = 13
  · simp [d]
  have no : (c == 13) = false := by simpa using d
  simp [a, b, d, no]

/-- Sources this long or shorter: nothing the lexer counts can then overflow. -/
def Short (s : Text) : Prop := s.length ≤ 1000000000

/-! The ends of runs. -/

theorem endOfLine_is (s : Text) (short : Short s) (a : Int) (low : 0 ≤ a) (high : a ≤ s.length + 2) :
    ∃ r, «lexer».«endOfLine» s a = pure r ∧ a ≤ r ∧ (r ≤ s.length ∨ r = a) ∧
      (byte s a ≠ 0 → byte s a ≠ 10 → a < r) := by
  unfold Short at short
  induction n : ((s.length : Int) - a).toNat generalizing a with
  | zero =>
    have past : byte s a = 0 := byte_past s a (by omega)
    refine ⟨a, ?_, by omega, .inr rfl, fun h => absurd past h⟩
    rw [«lexer».«endOfLine».eq_def]; simp [byteOr_is s a low, past]
  | succ k ih =>
    by_cases stop : byte s a = 0 ∨ byte s a = 10
    · refine ⟨a, ?_, by omega, .inr rfl, fun h g => by rcases stop with x | x <;> contradiction⟩
      rw [«lexer».«endOfLine».eq_def]
      rcases stop with x | x <;> simp [byteOr_is s a low, x]
    · rw [not_or] at stop
      have inside : a < s.length := inside_of_byte s a _ rfl stop.1
      obtain ⟨r, hr, le, top, _⟩ := ih (a + 1) (by omega) (by omega) (by omega)
      refine ⟨r, ?_, by omega, by omega, fun _ _ => by omega⟩
      rw [«lexer».«endOfLine».eq_def]
      have one := add_is a 1 (by omega) (by omega)
      simp [byteOr_is s a low, stop.1, stop.2, one, hr]

theorem endOfDigits_is (s : Text) (short : Short s) (a : Int) (low : 0 ≤ a) (high : a ≤ s.length + 2) :
    ∃ r, «lexer».«endOfDigits» s a = pure r ∧ a ≤ r ∧ (r ≤ s.length ∨ r = a) ∧
      (48 ≤ byte s a ∧ byte s a ≤ 57 → a < r) := by
  unfold Short at short
  induction n : ((s.length : Int) - a).toNat generalizing a with
  | zero =>
    have past : byte s a = 0 := byte_past s a (by omega)
    refine ⟨a, ?_, by omega, .inr rfl, fun h => by omega⟩
    rw [«lexer».«endOfDigits».eq_def]; simp [byteOr_is s a low, past, isDigit_is]
  | succ k ih =>
    by_cases digit : 48 ≤ byte s a ∧ byte s a ≤ 57
    · have inside : a < s.length := inside_of_byte s a _ rfl (by omega)
      obtain ⟨r, hr, le, top, _⟩ := ih (a + 1) (by omega) (by omega) (by omega)
      refine ⟨r, ?_, by omega, by omega, fun _ => by omega⟩
      rw [«lexer».«endOfDigits».eq_def]
      have one := add_is a 1 (by omega) (by omega)
      simp [byteOr_is s a low, isDigit_is, digit, one, hr]
    · refine ⟨a, ?_, by omega, .inr rfl, fun h => absurd h digit⟩
      rw [«lexer».«endOfDigits».eq_def]; simp [byteOr_is s a low, isDigit_is, digit]

def Named (c : Int) : Prop := (97 ≤ c ∧ c ≤ 122) ∨ (65 ≤ c ∧ c ≤ 90) ∨ (48 ≤ c ∧ c ≤ 57)

theorem endOfName_is (s : Text) (short : Short s) (a : Int) (low : 0 ≤ a) (high : a ≤ s.length + 2) :
    ∃ r, «lexer».«endOfName» s a = pure r ∧ a ≤ r ∧ (r ≤ s.length ∨ r = a) ∧ (Named (byte s a) → a < r) := by
  unfold Short at short
  unfold Named
  induction n : ((s.length : Int) - a).toNat generalizing a with
  | zero =>
    have past : byte s a = 0 := byte_past s a (by omega)
    refine ⟨a, ?_, by omega, .inr rfl, fun h => by omega⟩
    rw [«lexer».«endOfName».eq_def]
    simp [byteOr_is s a low, past, isDigit_is, isLower_is, isUpper_is]
  | succ k ih =>
    by_cases named : (97 ≤ byte s a ∧ byte s a ≤ 122) ∨ (65 ≤ byte s a ∧ byte s a ≤ 90) ∨
        (48 ≤ byte s a ∧ byte s a ≤ 57)
    · have inside : a < s.length := inside_of_byte s a _ rfl (by omega)
      obtain ⟨r, hr, le, top, _⟩ := ih (a + 1) (by omega) (by omega) (by omega)
      refine ⟨r, ?_, by omega, by omega, fun _ => by omega⟩
      rw [«lexer».«endOfName».eq_def]
      have one := add_is a 1 (by omega) (by omega)
      rcases named with h | h | h
      · simp [byteOr_is s a low, isDigit_is, isLower_is, isUpper_is, h, one, hr]
      · have no : ¬ (97 ≤ byte s a ∧ byte s a ≤ 122) := by omega
        simp [byteOr_is s a low, isDigit_is, isLower_is, isUpper_is, h, no, one, hr]
      · have no : ¬ (97 ≤ byte s a ∧ byte s a ≤ 122) := by omega
        have no' : ¬ (65 ≤ byte s a ∧ byte s a ≤ 90) := by omega
        simp [byteOr_is s a low, isDigit_is, isLower_is, isUpper_is, h, no, no', one, hr]
    · refine ⟨a, ?_, by omega, .inr rfl, fun h => absurd h named⟩
      rw [not_or, not_or] at named
      rw [«lexer».«endOfName».eq_def]
      simp [byteOr_is s a low, isDigit_is, isLower_is, isUpper_is, named.1, named.2.1, named.2.2]

theorem newlines_is (s : Text) (short : Short s) (a e : Int) (low : 0 ≤ a) (high : e ≤ s.length) :
    ∃ r, «lexer».«newlines» s a e = pure r ∧ 0 ≤ r ∧ (r = 0 ∨ r ≤ e - a) := by
  unfold Short at short
  induction n : (e - a).toNat generalizing a with
  | zero =>
    have done : a ≥ e := by omega
    refine ⟨0, ?_, by omega, .inl rfl⟩
    rw [«lexer».«newlines».eq_def]; simp [done]
  | succ k ih =>
    have more : ¬ a ≥ e := by omega
    obtain ⟨r, hr, pos, top⟩ := ih (a + 1) (by omega) (by omega)
    have one := add_is a 1 (by omega) (by omega)
    rw [«lexer».«newlines».eq_def]
    by_cases line : byte s a = 10
    · have two := add_is 1 r (by omega) (by omega)
      refine ⟨1 + r, ?_, by omega, .inr (by omega)⟩
      simp [more, byteAt_is s a low (by omega), line, one, hr, two]
    · refine ⟨r, ?_, pos, by omega⟩
      simp [more, byteAt_is s a low (by omega), line, one, hr]

/-! A computation with the lexer's `fail`: it gives a value or fails, and does not stop. -/

def Ends {σ ε α : Type} (x : E σ ε α) (P : α → Prop) : Prop :=
  ∀ s, (∃ v, x.run s = some (.ok v, s) ∧ P v) ∨ (∃ w, x.run s = some (.error (.raised w), s))

theorem ends_pure {σ ε α : Type} (v : α) (P : α → Prop) (h : P v) : Ends (pure v : E σ ε α) P :=
  fun s => .inl ⟨v, rfl, h⟩

theorem ends_bind {σ ε α β : Type} (x : E σ ε α) (f : α → E σ ε β) (P : α → Prop) (Q : β → Prop)
    (first : Ends x P) (then_ : ∀ v, P v → Ends (f v) Q) : Ends (x >>= f) Q := by
  intro s
  have run : (x >>= f).run s = (x.run s).bind (fun r => match r.1 with
      | .ok v => (f v).run r.2
      | .error e => some (.error e, r.2)) := by
    show Option.bind (x.run s) _ = _
    congr 1
    funext r
    obtain ⟨r, t⟩ := r
    cases r <;> rfl
  rcases first s with ⟨v, h, p⟩ | ⟨w, h⟩
  · rw [run, h]; exact then_ v p s
  · rw [run, h]; exact .inr ⟨w, rfl⟩

def Fails {σ ε : Type} (h : «lexer».«Fail».Ops σ ε) : Prop :=
  ∀ line message s, ∃ w, (h.«fail» line message).run s = some (.error (.raised w), s)

theorem ends_fail {σ ε β : Type} (h : «lexer».«Fail».Ops σ ε) (fails : Fails h) (line : Int) (message : Text)
    (f : Empty → E σ ε β) (P : β → Prop) : Ends (h.«fail» line message >>= f) P := by
  refine ends_bind _ _ (fun _ => False) _ (fun s => ?_) (fun _ no => no.elim)
  obtain ⟨w, hw⟩ := fails line message s
  exact .inr ⟨w, hw⟩

theorem ends_mono {σ ε α : Type} (x : E σ ε α) (P Q : α → Prop) (first : Ends x P) (more : ∀ v, P v → Q v) :
    Ends x Q := by
  intro s
  rcases first s with ⟨v, h, p⟩ | ⟨w, h⟩
  · exact .inl ⟨v, h, more v p⟩
  · exact .inr ⟨w, h⟩

theorem ends_stopped {σ ε α : Type} (h : «lexer».«Fail».Ops σ ε) (fails : Fails h) (line : Int) (message : Text)
    (P : α → Prop) : Ends (Trellis.stopped (h.«fail» line message) : E σ ε α) P :=
  ends_fail h fails line message _ P

/-- Text in which every `\` has the byte after it inside the run. -/
inductive Paired (s : Text) : Int → Int → Prop
  | done (a e : Int) : e ≤ a → Paired s a e
  | plain (a e : Int) : byte s a ≠ 92 → Paired s (a + 1) e → Paired s a e
  | escape (a e : Int) : byte s a = 92 → a + 2 ≤ e → Paired s (a + 2) e → Paired s a e

theorem escaped_ends {σ ε : Type} (h : «lexer».«Fail».Ops σ ε) (fails : Fails h) (escape : Text)
    (line : Int) (template : Bool) : Ends («lexer».«escaped» h escape line template) (fun _ => True) := by
  unfold «lexer».«escaped»
  simp only [pure_bind]
  repeat' split
  all_goals first
    | exact ends_pure _ _ trivial
    | exact ends_fail h fails _ _ _ _
    | exact ends_stopped h fails _ _ _

section
variable {σ ε : Type} (h : «lexer».«Fail».Ops σ ε) (fails : Fails h) (s : Text) (short : Short s)
include fails short

theorem closingQuote_ends (line a : Int) (low : 0 ≤ a) (high : a ≤ s.length + 2) :
    Ends («lexer».«closingQuote» h s a line) (fun r => a ≤ r ∧ r < s.length ∧ Paired s a r) := by
  unfold Short at short
  induction n : ((s.length : Int) - a).toNat using Nat.strongRecOn generalizing a with
  | _ k ih =>
    rw [«lexer».«closingQuote».eq_def]
    simp only [byteOr_is s a low, lift_pure, pure_bind]
    by_cases quote : byte s a = 34
    · have inside := inside_of_byte s a _ quote (by omega)
      simp only [lift_pure, pure_bind, quote, beq_self_eq_true, if_true]
      exact ends_pure _ _ ⟨by omega, inside, .done _ _ (by omega)⟩
    by_cases bad : byte s a = 0 ∨ byte s a = 10
    · rcases bad with b | b <;> simp [lift_pure, pure_bind, b] <;> first | exact ends_fail h fails _ _ _ _ | exact ends_stopped h fails _ _ _
    rw [not_or] at bad
    have inside := inside_of_byte s a _ rfl bad.1
    have one := add_is a 1 (by omega) (by omega)
    have two := add_is a 2 (by omega) (by omega)
    by_cases slash : byte s a = 92
    · simp only [lift_pure, pure_bind, slash, one, two, lift_pure, pure_bind, byteOr_is s (a + 1) (by omega)]
      by_cases bad' : byte s (a + 1) = 0 ∨ byte s (a + 1) = 10
      · rcases bad' with b | b <;> simp [lift_pure, pure_bind, b] <;> first | exact ends_fail h fails _ _ _ _ | exact ends_stopped h fails _ _ _
      rw [not_or] at bad'
      have inside' := inside_of_byte s (a + 1) _ rfl bad'.1
      simp [lift_pure, pure_bind, bad'.1, bad'.2]
      refine ends_mono _ _ _ (ih _ (by omega) (a + 2) (by omega) (by omega) rfl) (fun r p => ?_)
      exact ⟨by omega, p.2.1, .escape _ _ slash (by omega) p.2.2⟩
    · simp [lift_pure, pure_bind, quote, bad.1, bad.2, slash, one]
      refine ends_mono _ _ _ (ih _ (by omega) (a + 1) (by omega) (by omega) rfl) (fun r p => ?_)
      exact ⟨by omega, p.2.1, .plain _ _ slash p.2.2⟩

theorem endOfText_ends (line a : Int) (low : 0 ≤ a) (high : a ≤ s.length + 2) :
    Ends («lexer».«endOfText» h s a line)
      (fun r => a ≤ r ∧ r < s.length ∧ Paired s a r ∧ (byte s r = 96 ∨ (byte s r = 36 ∧ byte s (r + 1) = 123))) := by
  unfold Short at short
  induction n : ((s.length : Int) - a).toNat using Nat.strongRecOn generalizing a with
  | _ k ih =>
    rw [«lexer».«endOfText».eq_def]
    by_cases past : a ≥ Trellis.length s
    · simp only [past, decide_true, if_true]
      first | exact ends_fail h fails _ _ _ _ | exact ends_stopped h fails _ _ _
    have inside : a < s.length := by unfold Trellis.length at past; simp only [Int.ofNat_eq_natCast] at past; omega
    have one := add_is a 1 (by omega) (by omega)
    have two := add_is a 2 (by omega) (by omega)
    simp only [past, decide_false, Bool.false_eq_true, if_false, byteAt_is s a low inside, lift_pure, pure_bind]
    by_cases tick : byte s a = 96
    · simp [lift_pure, pure_bind, tick]
      exact ends_pure _ _ ⟨by omega, inside, .done _ _ (by omega), .inl tick⟩
    by_cases value : byte s a = 36 ∧ byte s (a + 1) = 123
    · simp [lift_pure, pure_bind, value.1, value.2, one, byteOr_is s (a + 1) (by omega)]
      exact ends_pure _ _ ⟨by omega, inside, .done _ _ (by omega), .inr value⟩
    have go : ∀ (w : Int), 0 < w → w ≤ 2 → (∀ r, a + w ≤ r → Paired s (a + w) r → Paired s a r) →
        Ends («lexer».«endOfText» h s (a + w) line)
          (fun r => a ≤ r ∧ r < s.length ∧ Paired s a r ∧ (byte s r = 96 ∨ (byte s r = 36 ∧ byte s (r + 1) = 123))) := by
      intro w pos small step
      refine ends_mono _ _ _ (ih _ (by omega) (a + w) (by omega) (by omega) rfl) (fun r p => ?_)
      exact ⟨by omega, p.2.1, step r p.1 p.2.2.1, p.2.2.2⟩
    have no : (byte s a == 96) = false := by simpa using tick
    by_cases dollar : byte s a = 36
    · have not123 : ¬ byte s (a + 1) = 123 := fun c => value ⟨dollar, c⟩
      simp [lift_pure, pure_bind, tick, dollar, not123, one, byteOr_is s (a + 1) (by omega)]
      exact go 1 (by omega) (by omega) (fun r _ p => .plain _ _ (by omega) p)
    by_cases slash : byte s a = 92
    · simp [lift_pure, pure_bind, slash, two]
      exact go 2 (by omega) (by omega) (fun r le p => .escape _ _ slash le p)
    · simp [lift_pure, pure_bind, tick, dollar, slash, one]
      exact go 1 (by omega) (by omega) (fun r _ p => .plain _ _ slash p)

theorem endOfWords_ends (line a : Int) (low : 0 ≤ a) (high : a ≤ s.length + 2) :
    Ends («lexer».«endOfWords» h s a line)
      (fun r => a ≤ r ∧ r < s.length ∧
        (byte s r = 96 ∨ byte s r = 60 ∨ byte s r = 123 ∨ (byte s r = 36 ∧ byte s (r + 1) = 123))) := by
  unfold Short at short
  induction n : ((s.length : Int) - a).toNat using Nat.strongRecOn generalizing a with
  | _ k ih =>
    rw [«lexer».«endOfWords».eq_def]
    by_cases past : a ≥ Trellis.length s
    · simp only [past, decide_true, if_true]
      first | exact ends_fail h fails _ _ _ _ | exact ends_stopped h fails _ _ _
    have inside : a < s.length := by unfold Trellis.length at past; simp only [Int.ofNat_eq_natCast] at past; omega
    have one := add_is a 1 (by omega) (by omega)
    have two := add_is a 2 (by omega) (by omega)
    simp only [past, decide_false, Bool.false_eq_true, if_false, byteAt_is s a low inside, lift_pure, pure_bind]
    by_cases tick : byte s a = 96
    · simp [lift_pure, pure_bind, tick]; exact ends_pure _ _ ⟨by omega, inside, .inl tick⟩
    by_cases angle : byte s a = 60
    · simp [lift_pure, pure_bind, angle]; exact ends_pure _ _ ⟨by omega, inside, .inr (.inl angle)⟩
    by_cases brace : byte s a = 123
    · simp [lift_pure, pure_bind, brace]; exact ends_pure _ _ ⟨by omega, inside, .inr (.inr (.inl brace))⟩
    by_cases value : byte s a = 36 ∧ byte s (a + 1) = 123
    · simp [lift_pure, pure_bind, value.1, value.2, one, byteOr_is s (a + 1) (by omega)]
      exact ends_pure _ _ ⟨by omega, inside, .inr (.inr (.inr value))⟩
    have go : ∀ (w : Int), 0 < w → w ≤ 2 →
        Ends («lexer».«endOfWords» h s (a + w) line)
          (fun r => a ≤ r ∧ r < s.length ∧
            (byte s r = 96 ∨ byte s r = 60 ∨ byte s r = 123 ∨ (byte s r = 36 ∧ byte s (r + 1) = 123))) := by
      intro w pos small
      refine ends_mono _ _ _ (ih _ (by omega) (a + w) (by omega) (by omega) rfl) (fun r p => ?_)
      exact ⟨by omega, p.2.1, p.2.2⟩
    by_cases dollar : byte s a = 36
    · have not123 : ¬ byte s (a + 1) = 123 := fun c => value ⟨dollar, c⟩
      simp [lift_pure, pure_bind, tick, angle, brace, dollar, not123, one, byteOr_is s (a + 1) (by omega)]
      exact go 1 (by omega) (by omega)
    by_cases slash : byte s a = 92
    · simp [lift_pure, pure_bind, slash, two]
      exact go 2 (by omega) (by omega)
    · simp [lift_pure, pure_bind, tick, angle, brace, dollar, slash, one]
      exact go 1 (by omega) (by omega)

theorem unescape_ends (line : Int) (template : Bool) (e : Int) (high : e ≤ s.length) (a : Int) (low : 0 ≤ a)
    (paired : Paired s a e) (done : Text) :
    Ends («lexer».«unescape» h s a e line template done) (fun _ => True) := by
  unfold Short at short
  induction n : (e - a).toNat using Nat.strongRecOn generalizing a done with
  | _ k ih =>
    rw [«lexer».«unescape».eq_def]
    by_cases over : a ≥ e
    · simp only [over, decide_true, if_true]; exact ends_pure _ _ trivial
    have inside : a < s.length := by omega
    have one := add_is a 1 (by omega) (by omega)
    have two := add_is a 2 (by omega) (by omega)
    simp only [over, decide_false, Bool.false_eq_true, if_false, byteAt_is s a low inside, lift_pure, pure_bind]
    by_cases slash : byte s a = 92
    · have next : a + 2 ≤ e ∧ Paired s (a + 2) e := by
        cases paired with
        | done _ _ c => omega
        | plain _ _ c _ => exact absurd slash c
        | escape _ _ _ c d => exact ⟨c, d⟩
      have cut := slice_is s (a + 1) (a + 2) (by omega) (by omega) (by omega)
      simp [lift_pure, pure_bind, slash, one, two, cut]
      refine ends_bind _ _ _ _ (escaped_ends h fails _ _ _) (fun meant _ => ?_)
      exact ih _ (by omega) (a + 2) (by omega) next.2 _ rfl
    · have next : Paired s (a + 1) e := by
        cases paired with
        | done _ _ c => omega
        | plain _ _ _ d => exact d
        | escape _ _ c _ _ => exact absurd c slash
      have cut := slice_is s a (a + 1) low (by omega) (by omega)
      simp [lift_pure, pure_bind, slash, one, cut]
      exact ih _ (by omega) (a + 1) (by omega) next _ rfl

end

/-! Words of an html block, with line breaks tidied away. -/

/-- The length of the lines, with one more for each. -/
def weight (lines : List Text) : Nat := (lines.map (fun l => l.length + 1)).sum

theorem weight_append (a b : List Text) : weight (a ++ b) = weight a + weight b := by
  simp [weight, List.sum_append_nat]

theorem weight_drop (lines : List Text) (n : Nat) (line : Text) (got : lines[n]? = some line) :
    weight (lines.drop n) = line.length + 1 + weight (lines.drop (n + 1)) := by
  obtain ⟨small, same⟩ := List.getElem?_eq_some_iff.mp got
  rw [List.drop_eq_getElem_cons small, same]
  simp [weight]

theorem intercalate_length (between : Text) (one : between.length = 1) (lines : List Text) :
    (between.intercalate lines).length ≤ weight lines := by
  induction lines with
  | nil => simp [List.intercalate, weight]
  | cons x rest ih =>
    cases rest with
    | nil => simp [List.intercalate, weight]
    | cons y more =>
      have : between.intercalate (x :: y :: more) = x ++ between ++ between.intercalate (y :: more) := by
        simp [List.intercalate, List.intersperse]
      rw [this]
      simp only [List.length_append, one]
      have w : weight (x :: y :: more) = x.length + 1 + weight (y :: more) := by simp [weight]
      omega

def newline : Text := text "\n"

theorem newline_length : (text "\n").length = 1 := by with_unfolding_all rfl
theorem space_length : (text " ").length = 1 := by with_unfolding_all rfl
theorem newline_byte : Trellis.byteAt (text "\n") 0 = pure 10 := by with_unfolding_all rfl

theorem matches_is (s : Text) (a : Int) (low : 0 ≤ a) (high : a < s.length) (short : Short s) :
    «standard/string».«matchesAt» s (text "\n") a 0 = pure (decide (byte s a = 10)) := by
  unfold Short at short
  have zero := add_is a 0 (by omega) (by omega)
  have len : Trellis.length (text "\n") = 1 := by unfold Trellis.length; rw [newline_length]; rfl
  have one : «standard/string».«matchesAt» s (text "\n") a 1 = pure true := by
    rw [«standard/string».«matchesAt».eq_def]; simp [len]
  have step := add_is 0 1 (by omega) (by omega)
  rw [«standard/string».«matchesAt».eq_def]
  rw [Int.add_zero] at zero
  by_cases c : byte s a = 10
  · simp [len, zero, byteAt_is s a low high, newline_byte, c, step, one]
  · simp [len, zero, byteAt_is s a low high, newline_byte, c]

theorem find_is (s : Text) (short : Short s) (a : Int) (low : 0 ≤ a) (high : a ≤ s.length) :
    ∃ r, «standard/string».«findFrom» s (text "\n") a = pure r ∧
      ∀ p, r = some p → a ≤ p ∧ p < s.length := by
  unfold Short at short
  have len : Trellis.length (text "\n") = 1 := by unfold Trellis.length; rw [newline_length]; rfl
  have size : Trellis.length s = (s.length : Int) := rfl
  have less := sub_is s.length 1 (by omega) (by omega)
  induction n : ((s.length : Int) - a).toNat generalizing a with
  | zero =>
    refine ⟨none, ?_, fun p c => nomatch c⟩
    rw [«standard/string».«findFrom».eq_def]
    have past : a > (s.length : Int) - 1 := by omega
    simp [len, size, less, past]
  | succ k ih =>
    have inside : a < s.length := by omega
    have notPast : ¬ a > (s.length : Int) - 1 := by omega
    rw [«standard/string».«findFrom».eq_def]
    by_cases c : byte s a = 10
    · refine ⟨some a, ?_, fun p e => by cases e; exact ⟨by omega, inside⟩⟩
      simp [len, size, less, notPast, matches_is s a low inside short, c]
    · obtain ⟨r, hr, found⟩ := ih (a + 1) (by omega) (by omega) (by omega)
      have one := add_is a 1 (by omega) (by omega)
      refine ⟨r, ?_, fun p e => by have := found p e; omega⟩
      simp [len, size, less, notPast, matches_is s a low inside short, c, one, hr]

theorem splitFrom_is (s : Text) (short : Short s) (start : Int) (low : 0 ≤ start) (high : start ≤ s.length)
    (done : List Text) :
    ∃ r, «standard/string».«splitFrom» s (text "\n") start done = pure r ∧
      weight r ≤ weight done + (s.length - start.toNat) + 1 := by
  have short' := short
  unfold Short at short'
  have len : Trellis.length (text "\n") = 1 := by unfold Trellis.length; rw [newline_length]; rfl
  have size : Trellis.length s = (s.length : Int) := rfl
  induction n : ((s.length : Int) - start).toNat using Nat.strongRecOn generalizing start done with
  | _ k ih =>
    obtain ⟨found, hf, inside⟩ := find_is s short start low high
    rw [«standard/string».«splitFrom».eq_def]
    cases found with
    | none =>
      have cut := slice_is s start s.length low high (by omega)
      refine ⟨done ++ [(s.drop start.toNat).take ((s.length : Int) - start).toNat], ?_, ?_⟩
      · simp [hf, size, cut]
      · rw [weight_append]; simp [weight]; omega
    | some p =>
      obtain ⟨le, lt⟩ := inside p rfl
      have cut := slice_is s start p low le (by omega)
      have one := add_is p 1 (by omega) (by omega)
      obtain ⟨r, hr, w⟩ := ih _ (by omega) (p + 1) (by omega) (by omega)
        (done ++ [(s.drop start.toNat).take (p - start).toNat]) rfl
      refine ⟨r, ?_, ?_⟩
      · simp [hf, len, one, cut, hr]
      · rw [weight_append] at w
        simp [weight] at w ⊢
        omega

theorem split_is (s : Text) (short : Short s) :
    ∃ r, «standard/string».«split» s (text "\n") = pure r ∧ weight r ≤ s.length + 1 := by
  obtain ⟨r, hr, w⟩ := splitFrom_is s short 0 (by omega) (by omega) []
  have no : (text "\n" == text "") = false := by with_unfolding_all rfl
  refine ⟨r, ?_, by simpa [weight] using w⟩
  unfold «standard/string».«split»
  simp [no, hr]

theorem trimStart_is (line : Text) (short : line.length ≤ 2000000000) (a : Int) (low : 0 ≤ a)
    (high : a ≤ line.length) :
    ∃ r, «lexer».«trimStart» line a = pure r ∧ r.length ≤ line.length := by
  have size : Trellis.length line = (line.length : Int) := rfl
  induction n : ((line.length : Int) - a).toNat generalizing a with
  | zero =>
    have no : ¬ a < (line.length : Int) := by omega
    have cut := slice_is line a line.length low high (by omega)
    refine ⟨(line.drop a.toNat).take ((line.length : Int) - a).toNat, ?_, by simp; omega⟩
    rw [«lexer».«trimStart».eq_def]; simp [size, no, cut]
  | succ k ih =>
    have inside : a < (line.length : Int) := by omega
    rw [«lexer».«trimStart».eq_def]
    by_cases blank : byte line a = 32 ∨ byte line a = 9 ∨ byte line a = 13
    · obtain ⟨r, hr, small⟩ := ih (a + 1) (by omega) (by omega) (by omega)
      have one := add_is a 1 (by omega) (by omega)
      refine ⟨r, ?_, small⟩
      simp [size, inside, byteAt_is line a low inside, isBlank_is, blank, one, hr]
    · have cut := slice_is line a line.length low high (by omega)
      refine ⟨(line.drop a.toNat).take ((line.length : Int) - a).toNat, ?_, by simp; omega⟩
      simp [size, inside, byteAt_is line a low inside, isBlank_is, blank, cut]

theorem trimEnd_is (line : Text) (short : line.length ≤ 2000000000) (e : Int) (low : 0 ≤ e)
    (high : e ≤ line.length) :
    ∃ r, «lexer».«trimEnd» line e = pure r ∧ r.length ≤ line.length := by
  induction n : e.toNat generalizing e with
  | zero =>
    have no : ¬ e > 0 := by omega
    have cut := slice_is line 0 e (by omega) low high
    refine ⟨(line.drop (0 : Int).toNat).take (e - 0).toNat, ?_, by simp; omega⟩
    rw [«lexer».«trimEnd».eq_def]; simp [no, cut]
  | succ k ih =>
    have more : e > 0 := by omega
    have one := sub_is e 1 (by omega) (by omega)
    have inside : e - 1 < (line.length : Int) := by omega
    rw [«lexer».«trimEnd».eq_def]
    by_cases blank : byte line (e - 1) = 32 ∨ byte line (e - 1) = 9 ∨ byte line (e - 1) = 13
    · obtain ⟨r, hr, small⟩ := ih (e - 1) (by omega) (by omega) (by omega)
      refine ⟨r, ?_, small⟩
      simp [more, one, byteAt_is line (e - 1) (by omega) inside, isBlank_is, blank, hr]
    · have cut := slice_is line 0 e (by omega) low high
      refine ⟨(line.drop (0 : Int).toNat).take (e - 0).toNat, ?_, by simp; omega⟩
      simp [more, one, byteAt_is line (e - 1) (by omega) inside, isBlank_is, blank, cut]

theorem line_small (lines : List Text) (n : Nat) (line : Text) (got : lines[n]? = some line) :
    line.length + 1 ≤ weight lines := by
  have := weight_drop lines n line got
  have split : weight lines = weight (lines.take n) + weight (lines.drop n) := by
    rw [← weight_append, List.take_append_drop]
  omega

theorem count_le (lines : List Text) : lines.length ≤ weight lines := by
  induction lines with
  | nil => simp [weight]
  | cons x rest ih =>
    have : weight (x :: rest) = x.length + 1 + weight rest := by simp [weight]
    simp only [List.length_cons]
    omega

theorem keptLines_is (lines : List Text) (short : weight lines ≤ 2000000000) (a : Int) (low : 0 ≤ a)
    (done : List Text) :
    ∃ r, «lexer».«keptLines» lines a done = pure r ∧ weight r ≤ weight done + weight (lines.drop a.toNat) := by
  have size : Trellis.length lines = (lines.length : Int) := rfl
  have count := count_le lines
  induction n : ((lines.length : Int) - a).toNat generalizing a done with
  | zero =>
    have past : a ≥ (lines.length : Int) := by omega
    refine ⟨done, ?_, by omega⟩
    rw [«lexer».«keptLines».eq_def]; simp [size, past]
  | succ k ih =>
    have inside : ¬ a ≥ (lines.length : Int) := by omega
    have small : a.toNat < lines.length := by omega
    have got : lines[a.toNat]? = some lines[a.toNat] := List.getElem?_eq_getElem small
    have at_ : Trellis.index lines a = pure lines[a.toNat] := by
      unfold Trellis.index; rw [if_neg (by omega), got]
    have fits := line_small _ _ _ got
    have last := sub_is lines.length 1 (by omega) (by omega)
    have one := add_is a 1 (by omega) (by omega)
    have next : (a + 1).toNat = a.toNat + 1 := by omega
    -- what is kept of the line at `a`
    have this_ : ∃ t : Text, t.length ≤ lines[a.toNat].length ∧
        «lexer».«keptLines» lines a done =
          «lexer».«keptLines» lines (a + 1) (if t = text "" then done else done ++ [t]) := by
      have left : ∃ l : Text, l.length ≤ lines[a.toNat].length ∧
          (a = 0 → l = lines[a.toNat]) ∧ (a ≠ 0 → «lexer».«trimStart» lines[a.toNat] 0 = pure l) := by
        by_cases z : a = 0
        · exact ⟨_, Nat.le_refl _, fun _ => rfl, fun c => absurd z c⟩
        · obtain ⟨l, hl, le⟩ := trimStart_is lines[a.toNat] (by omega) 0 (by omega) (by omega)
          exact ⟨l, le, fun c => absurd c z, fun _ => hl⟩
      obtain ⟨l, lsmall, isFirst, trimmed⟩ := left
      have right : ∃ t : Text, t.length ≤ l.length ∧ (a = (lines.length : Int) - 1 → t = l) ∧
          (a ≠ (lines.length : Int) - 1 → «lexer».«trimEnd» l (Trellis.length l) = pure t) := by
        by_cases final : a = (lines.length : Int) - 1
        · exact ⟨_, Nat.le_refl _, fun _ => rfl, fun c => absurd final c⟩
        · obtain ⟨t, ht, le⟩ := trimEnd_is l (by omega) l.length (by omega) (by omega)
          exact ⟨t, le, fun c => absurd c final, fun _ => ht⟩
      obtain ⟨t, tsmall, isLast, cut⟩ := right
      refine ⟨t, by omega, ?_⟩
      conv => lhs; rw [«lexer».«keptLines».eq_def]
      have size_ : Trellis.length lines = (lines.length : Int) := size
      simp only [size_, inside, decide_false, Bool.false_eq_true, if_false, pure_bind, bind_pure, at_, last]
      have finish : ∀ u : Text, (if (u == text "") = true then «lexer».«keptLines» lines (a + 1) done
          else «lexer».«keptLines» lines (a + 1) (done ++ [u])) =
          «lexer».«keptLines» lines (a + 1) (if u = text "" then done else done ++ [u]) := by
        intro u
        by_cases e : u = text "" <;> simp [e]
      by_cases z : a = 0
      · have el := isFirst z
        rw [if_pos (beq_iff_eq.mpr z)]
        by_cases final : a = (lines.length : Int) - 1
        · rw [if_pos (beq_iff_eq.mpr final), one, pure_bind, finish, isLast final, el]
        · have no : ¬ (a == (lines.length : Int) - 1) = true := fun c => final (beq_iff_eq.mp c)
          have c := cut final
          rw [el] at c
          rw [if_neg no, c, pure_bind, one, pure_bind, finish]
      · have nz : ¬ (a == 0) = true := fun c => z (beq_iff_eq.mp c)
        rw [if_neg nz, trimmed z, pure_bind]
        by_cases final : a = (lines.length : Int) - 1
        · rw [if_pos (beq_iff_eq.mpr final), one, pure_bind, finish, isLast final]
        · have no : ¬ (a == (lines.length : Int) - 1) = true := fun c => final (beq_iff_eq.mp c)
          rw [if_neg no, cut final, pure_bind, one, pure_bind, finish]
    obtain ⟨t, tsmall, same⟩ := this_
    obtain ⟨r, hr, w⟩ := ih (a + 1) (by omega) (if t = text "" then done else done ++ [t]) (by omega)
    refine ⟨r, by rw [same, hr], ?_⟩
    rw [weight_drop _ _ _ got]
    rw [next] at w
    by_cases empty : t = text ""
    · rw [if_pos empty] at w
      omega
    · rw [if_neg empty, weight_append] at w
      have : weight [t] = t.length + 1 := by simp [weight]
      omega

theorem tidied_is (w : Text) (short : w.length ≤ 1000000000) :
    ∃ t, «lexer».«tidied» w = pure t ∧ t.length ≤ w.length + 1 := by
  obtain ⟨lines, hl, small⟩ := split_is w short
  have size : Trellis.length lines = (lines.length : Int) := rfl
  unfold «lexer».«tidied»
  by_cases one : lines.length = 1
  · refine ⟨w, ?_, by omega⟩
    have : (lines.length : Int) = 1 := by omega
    simp [hl, size, this]
  · obtain ⟨kept, hk, fits⟩ := keptLines_is lines (by omega) 0 (by omega) []
    have no : ¬ (lines.length : Int) = 1 := by omega
    refine ⟨Trellis.join kept (text " "), by simp [hl, size, no, hk], ?_⟩
    have := intercalate_length (text " ") space_length kept
    unfold Trellis.join
    have empty : weight [] = 0 := rfl
    simp only [Int.toNat_zero, List.drop_zero] at fits
    omega

theorem sliceOr_is (s : Text) (short : s.length ≤ 2000000000) (a count : Int) (low : 0 ≤ a)
    (high : a ≤ s.length + 2) (some_ : 0 ≤ count) (small : count ≤ 3) :
    «lexer».«sliceOr» s a count =
      pure (if (s.length : Int) < a + count then text "" else (s.drop a.toNat).take count.toNat) := by
  have size : Trellis.length s = (s.length : Int) := rfl
  have sum := add_is a count (by omega) (by omega)
  unfold «lexer».«sliceOr»
  by_cases over : (s.length : Int) < a + count
  · simp [sum, size, over]
  · have cut := slice_is s a (a + count) low (by omega) (by omega)
    have width : (a + count - a).toNat = count.toNat := by omega
    simp [sum, size, over, cut, width]

section
variable {σ ε : Type} (h : «lexer».«Fail».Ops σ ε) (fails : Fails h)
include fails

theorem unescapeMarkup_ends (t : Text) (short : t.length ≤ 2000000000) (line a : Int) (low : 0 ≤ a)
    (high : a ≤ t.length + 2) (done : Text) :
    Ends («lexer».«unescapeMarkup» h t a line done) (fun _ => True) := by
  have size : Trellis.length t = (t.length : Int) := rfl
  induction n : ((t.length : Int) - a).toNat using Nat.strongRecOn generalizing a done with
  | _ k ih =>
    rw [«lexer».«unescapeMarkup».eq_def]
    by_cases over : a ≥ (t.length : Int)
    · simp only [size, over, decide_true, if_true]; exact ends_pure _ _ trivial
    have inside : a < t.length := by omega
    have one := add_is a 1 (by omega) (by omega)
    have two := add_is a 2 (by omega) (by omega)
    simp only [size, over, decide_false, Bool.false_eq_true, if_false, byteAt_is t a low inside, lift_pure, pure_bind]
    by_cases slash : byte t a = 92
    · have cut := sliceOr_is t short (a + 1) 1 (by omega) (by omega) (by omega) (by omega)
      simp only [slash, bne_self_eq_false, Bool.false_eq_true, if_false, one, cut, lift_pure, pure_bind]
      generalize (if (t.length : Int) < a + 1 + 1 then text "" else (t.drop (a + 1).toNat).take (1 : Int).toNat) = after
      have rest : ∀ meant : Text, Ends (do
          let next ← (liftM (Trellis.add a 2) : E σ ε Int)
          «lexer».«unescapeMarkup» h t next line (done ++ meant)) (fun _ => True) := by
        intro meant
        rw [two, lift_pure, pure_bind]
        exact ih _ (by omega) (a + 2) (by omega) (by omega) _ rfl
      repeat' split
      all_goals first
        | (simp only [two, lift_pure, pure_bind, bind_pure]; exact ih _ (by omega) (a + 2) (by omega) (by omega) _ rfl)
        | (refine ends_bind _ _ _ _ (escaped_ends h fails _ _ _) (fun meant _ => ?_)
           simp only [two, lift_pure, pure_bind, bind_pure]
           exact ih _ (by omega) (a + 2) (by omega) (by omega) _ rfl)
    · have cut := slice_is t a (a + 1) low (by omega) (by omega)
      have no : (byte t a != 92) = true := by simpa using slash
      simp only [no, if_true, one, cut, lift_pure, pure_bind, bind_pure]
      exact ih _ (by omega) (a + 1) (by omega) (by omega) _ rfl

end

/-! The scan itself. Every call to another of its functions is further on. -/

/-- What holds of a scan part way. -/
structure Good (s : Text) (st : S) : Prop where
  low : 0 ≤ st.«at»
  high : st.«at» ≤ s.length + 1
  line_low : 0 ≤ st.«line»
  line_high : st.«line» ≤ st.«at» + 1
  tokens : (st.«tokens».length : Int) ≤ 10 * st.«at» + 10
  holes : ∀ o ∈ st.«holes», 0 ≤ o.«open» ∧ o.«open» ≤ st.«at»

def grown (st : S) (kind content : Text) (e : Int) : S :=
  { «at» := e, «holes» := st.«holes», «line» := st.«line»,
    «tokens» := st.«tokens» ++ [{ «kind» := kind, «line» := st.«line», «text» := content }], «touching» := true }

theorem added_is (st : S) (kind content : Text) (e : Int) :
    «lexer».«added» st kind content e = pure (grown st kind content e) := rfl

theorem followsHtml_is (tokens : List Token) (short : tokens.length ≤ 100000000000) :
    ∃ b, «lexer».«followsHtml» tokens = pure b := by
  have size : Trellis.length tokens = (tokens.length : Int) := rfl
  unfold «lexer».«followsHtml»
  by_cases none_ : tokens.length = 0
  · exact ⟨false, by simp [size, none_]⟩
  have no : ¬ (tokens.length : Int) = 0 := by omega
  have less := sub_is tokens.length 1 (by omega) (by omega)
  have small : tokens.length - 1 < tokens.length := by omega
  have at_ : Trellis.index tokens ((tokens.length : Int) - 1) = pure tokens[tokens.length - 1] := by
    unfold Trellis.index
    have place : ((tokens.length : Int) - 1).toNat = tokens.length - 1 := by omega
    rw [if_neg (by omega), place, List.getElem?_eq_getElem small]
  refine ⟨tokens[tokens.length - 1].«kind» == text "lower" && tokens[tokens.length - 1].«text» == text "html", ?_⟩
  simp only [size, beq_iff_eq, no, if_false, pure_bind, bind_pure, less, at_]
  by_cases k : tokens[tokens.length - 1].«kind» = text "lower"
  · simp [k]
  · have n : (tokens[tokens.length - 1].«kind» == text "lower") = false := beq_eq_false_iff_ne.mpr k
    simp [k, n]

theorem readsElement_is (tokens : List Token) (short : tokens.length ≤ 100000000000) :
    ∃ b, «lexer».«readsElement» tokens = pure b := by
  have size : Trellis.length tokens = (tokens.length : Int) := rfl
  unfold «lexer».«readsElement»
  by_cases none_ : tokens.length = 0
  · exact ⟨false, by simp [size, none_]⟩
  have no : ¬ (tokens.length : Int) = 0 := by omega
  have less := sub_is tokens.length 1 (by omega) (by omega)
  have small : tokens.length - 1 < tokens.length := by omega
  have at_ : Trellis.index tokens ((tokens.length : Int) - 1) = pure tokens[tokens.length - 1] := by
    unfold Trellis.index
    have place : ((tokens.length : Int) - 1).toNat = tokens.length - 1 := by omega
    rw [if_neg (by omega), place, List.getElem?_eq_getElem small]
  simp only [size, beq_iff_eq, no, if_false, pure_bind, bind_pure, less, at_]
  repeat' split
  all_goals exact ⟨_, rfl⟩

section
variable {σ ε : Type} (h : «lexer».«Fail».Ops σ ε) (fails : Fails h) (s : Text) (short : Short s)
include fails short

abbrev Fine {σ ε : Type} (x : E σ ε (List Token)) : Prop := Ends x (fun _ => True)

/-- The four that another of them calls, from any place past `a`. -/
def Further (a : Int) : Prop :=
  ∀ st : S, Good s st → a < st.«at» →
    Fine («lexer».«scan» h s st) ∧ Fine («lexer».«scanTemplate» h s st) ∧
      Fine («lexer».«scanContent» h s st) ∧ Fine («lexer».«scanTag» h s st)

theorem push_fine (a : Int) (ih : Further h s a) (st : S) (kind content : Text) (e : Int)
    (past : a < e) (top : e ≤ s.length + 1) (low : 0 ≤ e) (line_low : 0 ≤ st.«line»)
    (line_high : st.«line» ≤ e + 1) (tokens : (st.«tokens».length : Int) + 1 ≤ 10 * e + 10)
    (holes : ∀ o ∈ st.«holes», 0 ≤ o.«open» ∧ o.«open» ≤ e) :
    Fine («lexer».«push» h s st kind content e) := by
  rw [«lexer».«push».eq_def]
  simp only [added_is, lift_pure, pure_bind, bind_pure]
  exact (ih (grown st kind content e)
    ⟨low, top, line_low, line_high, by simpa [grown] using tokens, holes⟩ past).1

theorem scanTagName_ends (st : S) (low : 0 ≤ st.«at») (high : st.«at» ≤ s.length + 1) :
    Ends («lexer».«scanTagName» h s st)
      (fun r => ∃ e content, st.«at» < e ∧ e ≤ s.length ∧ r = grown st (text "tag") content e) := by
  unfold «lexer».«scanTagName»
  simp only [byteOr_is s _ low, isLower_is, lift_pure, pure_bind]
  by_cases small : 97 ≤ byte s st.«at» ∧ byte s st.«at» ≤ 122
  · have inside : st.«at» < s.length := inside_of_byte s _ _ rfl (by omega)
    obtain ⟨e, he, le, top, more⟩ := endOfName_is s short st.«at» low (by omega)
    have past := more (.inl small)
    have cut := slice_is s st.«at» e low le (by omega)
    simp only [small, decide_true, Bool.not_true, Bool.false_eq_true, if_false, he, cut, added_is, lift_pure,
      pure_bind, bind_pure, and_self]
    exact ends_pure _ _ ⟨e, _, past, by omega, rfl⟩
  · simp only [small, decide_false, Bool.not_false, if_true]
    first | exact ends_fail h fails _ _ _ _ | exact ends_stopped h fails _ _ _

theorem scanTemplate_fine (st : S) (good : Good s st) (ih : Further h s st.«at») :
    Fine («lexer».«scanTemplate» h s st) := by
  have short' := short
  unfold Short at short'
  obtain ⟨low, high, line_low, line_high, tokens, holes⟩ := good
  rw [«lexer».«scanTemplate».eq_def]
  refine ends_bind _ _ _ _ (endOfText_ends h fails s short _ _ low (by omega)) (fun r ⟨le, lt, paired, ends_⟩ => ?_)
  try simp only [pure_bind]
  refine ends_bind _ _ _ _ (unescape_ends h fails s short _ true r (by omega) _ low paired _) (fun content _ => ?_)
  obtain ⟨m, hm, pos, top⟩ := newlines_is s short st.«at» r low (by omega)
  have sum := add_is st.«line» m (by omega) (by omega)
  have one := add_is r 1 (by omega) (by omega)
  have two := add_is r 2 (by omega) (by omega)
  have held : ∀ o ∈ st.«holes», 0 ≤ o.«open» ∧ o.«open» ≤ r + 1 := fun o ho => by
    have := holes o ho; omega
  simp only [pure_bind, added_is, grown, hm, sum, lift_pure, byteAt_is s r (by omega) lt]
  by_cases tick : byte s r = 96
  · simp only [tick, beq_self_eq_true, if_true, one, lift_pure, pure_bind, bind_pure]
    exact push_fine h fails s short _ ih _ _ _ _ (by omega) (by omega) (by omega) (by simp; omega)
      (by simp; omega) (by simp; omega) (by simpa using held)
  · have no : ¬ (byte s r == 96) = true := fun c => tick (beq_iff_eq.mp c)
    have value : byte s r = 36 ∧ byte s (r + 1) = 123 := by
      rcases ends_ with c | c
      · exact absurd c tick
      · exact c
    have next : r + 1 < s.length := inside_of_byte s _ _ value.2 (by omega)
    simp only [no, if_false, two, lift_pure, pure_bind, bind_pure, «lexer».«within», List.singleton_append]
    refine push_fine h fails s short _ ih _ _ _ _ (by omega) (by omega) (by omega) (by simp; omega)
      (by simp; omega) (by simp; omega) ?_
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨by simp, by show (0 : Int) ≤ r + 2; omega⟩
    · have := holes o ho; omega

theorem scanContent_fine (st : S) (good : Good s st) (ih : Further h s st.«at») :
    Fine («lexer».«scanContent» h s st) := by
  have short' := short
  unfold Short at short'
  obtain ⟨low, high, line_low, line_high, tokens, holes⟩ := good
  rw [«lexer».«scanContent».eq_def]
  refine ends_bind _ _ _ _ (endOfWords_ends h fails s short _ _ low (by omega)) (fun r ⟨le, lt, ends_⟩ => ?_)
  have cut := slice_is s st.«at» r low le (by omega)
  have width : ((s.drop st.«at».toNat).take (r - st.«at»).toNat).length ≤ 1000000000 := by
    simp; omega
  obtain ⟨t, ht, tsmall⟩ := tidied_is _ width
  simp only [pure_bind, cut, ht, lift_pure]
  refine ends_bind _ _ _ _ (unescapeMarkup_ends h fails t (by omega) _ 0 (by omega) (by omega) _)
    (fun content _ => ?_)
  obtain ⟨m, hm, pos, top⟩ := newlines_is s short st.«at» r low (by omega)
  have sum := add_is st.«line» m (by omega) (by omega)
  have one := add_is r 1 (by omega) (by omega)
  have two := add_is r 2 (by omega) (by omega)
  -- the state after the words, whether or not there were any
  have rest : ∀ after : S, after.«at» = r → after.«holes» = st.«holes» →
      (after.«tokens».length : Int) ≤ st.«tokens».length + 1 →
      Fine (do
        let n ← (liftM («lexer».«newlines» s st.«at» r) : E σ ε Int)
        let l ← (liftM (Trellis.add st.«line» n) : E σ ε Int)
        let moved : S := «record at holes line tokens touching».mk after.«at» after.«holes» l after.«tokens» after.«touching»
        let c ← (liftM (Trellis.byteAt s r) : E σ ε Int)
        if (c == 96) = true then do
          let e ← (liftM (Trellis.add r 1) : E σ ε Int)
          «lexer».«push» h s moved (text "word") (text "`") e
        else if (c == 36) = true then do
          let w ← (liftM («lexer».«within» moved (text "content")) : E σ ε S)
          let e ← (liftM (Trellis.add r 2) : E σ ε Int)
          «lexer».«push» h s w (text "word") (text "${") e
        else if (c == 123) = true then do
          let w ← (liftM («lexer».«within» moved (text "content")) : E σ ε S)
          let e ← (liftM (Trellis.add r 1) : E σ ε Int)
          «lexer».«push» h s w (text "symbol") (text "{") e
        else do
          let e ← (liftM (Trellis.add r 1) : E σ ε Int)
          let b ← (liftM («lexer».«byteOr» s e) : E σ ε Int)
          if (b == 47) = true then do
            let e2 ← (liftM (Trellis.add r 2) : E σ ε Int)
            let slash ← (liftM («lexer».«added» moved (text "symbol") (text "</") e2) : E σ ε S)
            let named ← «lexer».«scanTagName» h s slash
            let b2 ← (liftM («lexer».«byteOr» s named.«at») : E σ ε Int)
            if (b2 != 62) = true then
              Trellis.stopped (h.«fail» named.«line» (text "a closing tag is written </name>"))
            else do
              let e3 ← (liftM (Trellis.add named.«at» 1) : E σ ε Int)
              let closed ← (liftM («lexer».«added» named (text "symbol") (text ">") e3) : E σ ε S)
              «lexer».«scanContent» h s closed
          else do
            let e4 ← (liftM (Trellis.add r 1) : E σ ε Int)
            let opened ← (liftM («lexer».«added» moved (text "symbol") (text "<") e4) : E σ ε S)
            let named ← «lexer».«scanTagName» h s opened
            «lexer».«scanTag» h s named) := by
    intro after at_r held_ count
    have held : ∀ o ∈ after.«holes», 0 ≤ o.«open» ∧ o.«open» ≤ r + 1 := fun o ho => by
      rw [held_] at ho; have := holes o ho; omega
    have inner : ∀ o ∈ ({ «back» := text "content", «open» := 0 } : Hole) :: after.«holes»,
        0 ≤ o.«open» ∧ o.«open» ≤ r + 1 := fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨by simp, by show (0 : Int) ≤ r + 1; omega⟩
      · exact held o ho
    simp only [hm, sum, lift_pure, pure_bind, byteAt_is s r (by omega) lt]
    by_cases tick : byte s r = 96
    · rw [if_pos (beq_iff_eq.mpr tick), one, lift_pure, pure_bind]
      exact push_fine h fails s short _ ih _ _ _ _ (by omega) (by omega) (by omega) (by simp; omega)
        (by simp; omega) (by simp; omega) held
    have n96 : ¬ (byte s r == 96) = true := fun c => tick (beq_iff_eq.mp c)
    rw [if_neg n96]
    by_cases dollar : byte s r = 36
    · have next : byte s (r + 1) = 123 := by
        rcases ends_ with c | c | c | c
        · omega
        · omega
        · omega
        · exact c.2
      have : r + 1 < s.length := inside_of_byte s _ _ next (by omega)
      rw [if_pos (beq_iff_eq.mpr dollar)]
      simp only [«lexer».«within», List.singleton_append, lift_pure, pure_bind, two]
      refine push_fine h fails s short _ ih _ _ _ _ (by omega) (by omega) (by omega) (by simp; omega)
        (by simp; omega) (by simp; omega) (fun o ho => ?_)
      have := inner o ho; omega
    have n36 : ¬ (byte s r == 36) = true := fun c => dollar (beq_iff_eq.mp c)
    rw [if_neg n36]
    by_cases brace : byte s r = 123
    · rw [if_pos (beq_iff_eq.mpr brace)]
      simp only [«lexer».«within», List.singleton_append, lift_pure, pure_bind, one]
      exact push_fine h fails s short _ ih _ _ _ _ (by omega) (by omega) (by omega) (by simp; omega)
        (by simp; omega) (by simp; omega) inner
    have n123 : ¬ (byte s r == 123) = true := fun c => brace (beq_iff_eq.mp c)
    rw [if_neg n123]
    simp only [one, lift_pure, pure_bind, byteOr_is s (r + 1) (by omega)]
    by_cases closing : byte s (r + 1) = 47
    · have : r + 1 < s.length := inside_of_byte s _ _ closing (by omega)
      rw [if_pos (beq_iff_eq.mpr closing)]
      simp only [two, added_is, grown, lift_pure, pure_bind]
      refine ends_bind _ _ _ _ (scanTagName_ends h fails s short _ (by simp; omega) (by simp; omega))
        (fun named ⟨e, content', more, top', shape⟩ => ?_)
      subst shape
      simp only [grown] at more
      have e_low : 0 ≤ e := by omega
      simp only [grown, byteOr_is s e e_low, lift_pure, pure_bind]
      by_cases close : byte s e = 62
      · have no : ¬ (byte s e != 62) = true := by simp [close]
        have : e < s.length := inside_of_byte s _ _ close (by omega)
        have three := add_is e 1 (by omega) (by omega)
        rw [if_neg no]
        simp only [three, added_is, grown, lift_pure, pure_bind]
        refine (ih _ ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, ?_⟩
          (by simp; omega)).2.2.1
        intro o ho
        have := held o ho; simp; omega
      · have yes : (byte s e != 62) = true := by simpa using close
        rw [if_pos yes]
        first | exact ends_fail h fails _ _ _ _ | exact ends_stopped h fails _ _ _
    · have no : ¬ (byte s (r + 1) == 47) = true := fun c => closing (beq_iff_eq.mp c)
      rw [if_neg no]
      simp only [one, added_is, grown, lift_pure, pure_bind]
      refine ends_bind _ _ _ _ (scanTagName_ends h fails s short _ (by simp; omega) (by simp; omega))
        (fun named ⟨e, content', more, top', shape⟩ => ?_)
      subst shape
      simp only [grown] at more
      refine (ih _ ⟨by simp [grown]; omega, by simp [grown]; omega, by simp [grown]; omega,
        by simp [grown]; omega, by simp [grown]; omega, ?_⟩ (by simp [grown]; omega)).2.2.2
      intro o ho
      have := held o ho; simp [grown]; omega
  by_cases empty : (content == text "") = true
  · rw [if_pos empty]
    exact rest («record at holes line tokens touching».mk r st.«holes» st.«line» st.«tokens» st.«touching»)
      rfl rfl (by simp; omega)
  · rw [if_neg empty, added_is]
    exact rest (grown st (text "text") content r) rfl rfl (by simp [grown])

theorem scanTag_fine (st : S) (good : Good s st) (ih : Further h s st.«at») :
    Fine («lexer».«scanTag» h s st) := by
  have short' := short
  unfold Short at short'
  obtain ⟨low, high, line_low, line_high, tokens, holes⟩ := good
  rw [«lexer».«scanTag».eq_def]
  simp only [byteOr_is s _ low, lift_pure, pure_bind]
  have one := add_is st.«at» 1 (by omega) (by omega)
  have two := add_is st.«at» 2 (by omega) (by omega)
  have bump := add_is st.«line» 1 (by omega) (by omega)
  -- going on inside the tag, further along
  have on : ∀ (e line : Int) (more : List Token) (touching : Bool), st.«at» < e → e ≤ s.length →
      0 ≤ line → line ≤ e + 1 → (more.length : Int) ≤ st.«tokens».length + 1 →
      Fine («lexer».«scanTag» h s («record at holes line tokens touching».mk e st.«holes» line more touching)) := by
    intro e line more touching past top l0 l1 count
    refine (ih _ ⟨by simp; omega, by simp; omega, l0, l1, by simp; omega, ?_⟩ past).2.2.2
    intro o ho
    have := holes o ho; simp; omega
  have inside : ∀ c : Int, byte s st.«at» = c → c ≠ 0 → st.«at» < s.length := fun c => inside_of_byte s _ c
  by_cases newline : byte s st.«at» = 10
  · have := inside _ newline (by omega)
    rw [if_pos (beq_iff_eq.mpr newline)]
    simp only [one, bump, lift_pure, pure_bind, bind_pure]
    exact on _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [if_neg (fun c => newline (beq_iff_eq.mp c))]
  by_cases blank : byte s st.«at» = 32 ∨ byte s st.«at» = 9 ∨ byte s st.«at» = 13
  · have : st.«at» < s.length := by
      rcases blank with b | b | b <;> exact inside _ b (by omega)
    have go : Fine («lexer».«scanTag» h s («record at holes line tokens touching».mk (st.«at» + 1)
        st.«holes» st.«line» st.«tokens» st.«touching»)) :=
      on _ _ _ _ (by omega) (by omega) line_low (by omega) (by omega)
    rcases blank with b | b | b <;> simp [b, one, lift_pure] <;> exact go
  have n32 : (byte s st.«at» == 32) = false := beq_eq_false_iff_ne.mpr (fun c => blank (.inl c))
  have n9 : (byte s st.«at» == 9) = false := beq_eq_false_iff_ne.mpr (fun c => blank (.inr (.inl c)))
  have n13 : (byte s st.«at» == 13) = false := beq_eq_false_iff_ne.mpr (fun c => blank (.inr (.inr c)))
  simp only [n32, n9, n13, Bool.false_eq_true, if_false, pure_bind, isLower_is, lift_pure]
  by_cases small : 97 ≤ byte s st.«at» ∧ byte s st.«at» ≤ 122
  · have := inside _ rfl (show byte s st.«at» ≠ 0 by omega)
    obtain ⟨e, he, le, top, further⟩ := endOfName_is s short st.«at» low (by omega)
    have past := further (.inl small)
    have cut := slice_is s st.«at» e low le (by omega)
    simp only [small, decide_true, if_true, he, cut, added_is, grown, lift_pure, pure_bind, bind_pure, and_self]
    exact on _ _ _ _ past (by omega) line_low (by omega) (by simp)
  simp only [small, decide_false, Bool.false_eq_true, if_false, pure_bind]
  by_cases equals : byte s st.«at» = 61
  · have := inside _ equals (by omega)
    rw [if_pos (beq_iff_eq.mpr equals)]
    simp only [one, added_is, grown, lift_pure, pure_bind, bind_pure]
    exact on _ _ _ _ (by omega) (by omega) line_low (by omega) (by simp)
  rw [if_neg (fun c => equals (beq_iff_eq.mp c))]
  by_cases quote : byte s st.«at» = 34
  · have := inside _ quote (by omega)
    rw [if_pos (beq_iff_eq.mpr quote)]
    simp only [one, lift_pure, pure_bind]
    refine ends_bind _ _ _ _ (closingQuote_ends h fails s short _ _ (by omega) (by omega))
      (fun q ⟨le, lt, paired⟩ => ?_)
    try simp only [pure_bind]
    refine ends_bind _ _ _ _ (unescape_ends h fails s short _ false q (by omega) _ (by omega) paired _)
      (fun content _ => ?_)
    have after := add_is q 1 (by omega) (by omega)
    simp only [after, added_is, grown, lift_pure, pure_bind, bind_pure]
    exact on _ _ _ _ (by omega) (by omega) line_low (by omega) (by simp)
  rw [if_neg (fun c => quote (beq_iff_eq.mp c))]
  by_cases brace : byte s st.«at» = 123
  · have := inside _ brace (by omega)
    rw [if_pos (beq_iff_eq.mpr brace)]
    simp only [«lexer».«within», List.singleton_append, one, lift_pure, pure_bind, bind_pure]
    refine push_fine h fails s short _ ih _ _ _ _ (by omega) (by omega) (by omega) (by simp; omega)
      (by simp; omega) (by simp; omega) (fun o ho => ?_)
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨by simp, by show (0 : Int) ≤ st.«at» + 1; omega⟩
    · have := holes o ho; omega
  rw [if_neg (fun c => brace (beq_iff_eq.mp c))]
  by_cases close : byte s st.«at» = 62
  · have := inside _ close (by omega)
    rw [if_pos (beq_iff_eq.mpr close)]
    simp only [one, added_is, grown, lift_pure, pure_bind, bind_pure]
    refine (ih _ ⟨by simp; omega, by simp; omega, by simpa using line_low, by simp; omega, by simp; omega, ?_⟩
      (by show st.«at» < st.«at» + 1; omega)).2.2.1
    intro o ho
    have := holes o ho; simp; omega
  rw [if_neg (fun c => close (beq_iff_eq.mp c))]
  by_cases both_ : byte s st.«at» = 47 ∧ byte s (st.«at» + 1) = 62
  · have : st.«at» + 1 < s.length := inside_of_byte s _ _ both_.2 (by omega)
    simp only [both_.1, both_.2, beq_self_eq_true, if_true, one, two, added_is, grown, lift_pure, pure_bind,
      bind_pure, byteOr_is s (st.«at» + 1) (by omega)]
    refine (ih _ ⟨by simp; omega, by simp; omega, by simpa using line_low, by simp; omega, by simp; omega, ?_⟩
      (by simp; omega)).2.2.1
    intro o ho
    have := holes o ho; simp; omega
  have failed : ∀ (P : List Token → Prop) line message,
      Ends (Trellis.stopped (h.«fail» line message) : E σ ε (List Token)) P :=
    fun P line message => by
      first | exact ends_fail h fails _ _ _ _ | exact ends_stopped h fails _ _ _
  by_cases slash : byte s st.«at» = 47
  · have no : (byte s (st.«at» + 1) == 62) = false := beq_eq_false_iff_ne.mpr (fun c => both_ ⟨slash, c⟩)
    simp only [slash, beq_self_eq_true, if_true, one, no, Bool.false_eq_true, if_false, lift_pure, pure_bind,
      bind_pure, byteOr_is s (st.«at» + 1) (by omega)]
    exact failed _ _ _
  · have no : (byte s st.«at» == 47) = false := beq_eq_false_iff_ne.mpr slash
    simp only [no, Bool.false_eq_true, if_false, pure_bind, bind_pure]
    exact failed _ _ _

theorem scanNumber_fine (st : S) (good : Good s st) (ih : Further h s st.«at»)
    (digit : 48 ≤ byte s st.«at» ∧ byte s st.«at» ≤ 57) : Fine («lexer».«scanNumber» h s st) := by
  have short' := short
  unfold Short at short'
  obtain ⟨low, high, line_low, line_high, tokens, holes⟩ := good
  have inside : st.«at» < s.length := inside_of_byte s _ _ rfl (by omega)
  obtain ⟨w, hw, le, top, more⟩ := endOfDigits_is s short st.«at» low (by omega)
  have past := more digit
  have cut := slice_is s st.«at» w low le (by omega)
  have one := add_is w 1 (by omega) (by omega)
  have held : ∀ e, st.«at» ≤ e → ∀ o ∈ st.«holes», 0 ≤ o.«open» ∧ o.«open» ≤ e := fun e le' o ho => by
    have := holes o ho; omega
  rw [«lexer».«scanNumber».eq_def]
  simp only [hw, lift_pure, pure_bind, byteOr_is s w (by omega)]
  have whole : Fine («lexer».«push» h s st (text "integer") ((s.drop st.«at».toNat).take (w - st.«at»).toNat) w) :=
    push_fine h fails s short _ ih _ _ _ _ past (by omega) (by omega) line_low (by omega) (by omega)
      (held _ le)
  by_cases point : byte s w = 46 ∧ 48 ≤ byte s (w + 1) ∧ byte s (w + 1) ≤ 57
  · have : w + 1 < s.length := inside_of_byte s _ _ rfl (show byte s (w + 1) ≠ 0 by omega)
    obtain ⟨e, he, le', top', more'⟩ := endOfDigits_is s short (w + 1) (by omega) (by omega)
    have past' := more' point.2
    have cut' := slice_is s st.«at» e low (by omega) (by omega)
    simp only [point.1, beq_self_eq_true, if_true, one, lift_pure, pure_bind, byteOr_is s (w + 1) (by omega),
      isDigit_is, point.2, decide_true, and_self, he, cut', bind_pure]
    exact push_fine h fails s short _ ih _ _ _ _ (by omega) (by omega) (by omega) line_low (by omega)
      (by omega) (held _ (by omega))
  · by_cases dot : byte s w = 46
    · have no : ¬ (48 ≤ byte s (w + 1) ∧ byte s (w + 1) ≤ 57) := fun c => point ⟨dot, c⟩
      simp only [dot, beq_self_eq_true, if_true, one, lift_pure, pure_bind, byteOr_is s (w + 1) (by omega),
        isDigit_is, no, decide_false, Bool.false_eq_true, if_false, cut, bind_pure]
      exact whole
    · have no : (byte s w == 46) = false := beq_eq_false_iff_ne.mpr dot
      simp only [no, Bool.false_eq_true, if_false, pure_bind, cut, lift_pure, bind_pure]
      exact whole

theorem scanName_fine (st : S) (good : Good s st) (ih : Further h s st.«at»)
    (letter : (97 ≤ byte s st.«at» ∧ byte s st.«at» ≤ 122) ∨ (65 ≤ byte s st.«at» ∧ byte s st.«at» ≤ 90)) :
    Fine («lexer».«scanName» h s st) := by
  have short' := short
  unfold Short at short'
  obtain ⟨low, high, line_low, line_high, tokens, holes⟩ := good
  have inside : st.«at» < s.length := inside_of_byte s _ _ rfl (show byte s st.«at» ≠ 0 by omega)
  obtain ⟨e, he, le, top, more⟩ := endOfName_is s short st.«at» low (by omega)
  have past := more (by unfold Named; omega)
  have cut := slice_is s st.«at» e low le (by omega)
  have push : ∀ kind content, Fine («lexer».«push» h s st kind content e) := fun kind content =>
    push_fine h fails s short _ ih _ _ _ _ past (by omega) (by omega) line_low (by omega) (by omega)
      (fun o ho => by have := holes o ho; omega)
  rw [«lexer».«scanName».eq_def]
  simp only [he, cut, byteAt_is s _ low inside, isUpper_is, lift_pure, pure_bind, bind_pure]
  repeat' split
  all_goals first
    | exact push _ _
    | exact ends_fail h fails _ _ _ _
    | exact ends_stopped h fails _ _ _

theorem scanString_fine (st : S) (good : Good s st) (ih : Further h s st.«at»)
    (quote : byte s st.«at» = 34) : Fine («lexer».«scanString» h s st) := by
  have short' := short
  unfold Short at short'
  obtain ⟨low, high, line_low, line_high, tokens, holes⟩ := good
  have inside : st.«at» < s.length := inside_of_byte s _ _ quote (by omega)
  have one := add_is st.«at» 1 (by omega) (by omega)
  rw [«lexer».«scanString».eq_def]
  simp only [one, lift_pure, pure_bind]
  refine ends_bind _ _ _ _ (closingQuote_ends h fails s short _ _ (by omega) (by omega))
    (fun q ⟨le, lt, paired⟩ => ?_)
  try simp only [pure_bind]
  refine ends_bind _ _ _ _ (unescape_ends h fails s short _ false q (by omega) _ (by omega) paired _)
    (fun content _ => ?_)
  have after := add_is q 1 (by omega) (by omega)
  simp only [after, lift_pure, pure_bind, bind_pure]
  exact push_fine h fails s short _ ih _ _ _ _ (by omega) (by omega) (by omega) line_low (by omega) (by omega)
    (fun o ho => by have := holes o ho; omega)

theorem scanBrace_fine (st : S) (good : Good s st) (ih : Further h s st.«at») (content : Text)
    (inside : st.«at» < s.length) : Fine («lexer».«scanBrace» h s st content) := by
  have short' := short
  unfold Short at short'
  obtain ⟨low, high, line_low, line_high, tokens, holes⟩ := good
  have one := add_is st.«at» 1 (by omega) (by omega)
  have push : ∀ (held : List Hole), (∀ o ∈ held, 0 ≤ o.«open» ∧ o.«open» ≤ st.«at» + 1) →
      Fine («lexer».«push» h s («record at holes line tokens touching».mk st.«at» held st.«line» st.«tokens»
        st.«touching») (text "symbol") content (st.«at» + 1)) := fun held small =>
    push_fine h fails s short _ ih _ _ _ _ (by omega) (by omega) (by omega) (by simp; omega)
      (by simp; omega) (by simp; omega) small
  rw [«lexer».«scanBrace».eq_def]
  cases held : st.«holes» with
  | nil =>
    simp only [one, lift_pure, pure_bind, bind_pure]
    exact push_fine h fails s short _ ih _ _ _ _ (by omega) (by omega) (by omega) line_low (by omega) (by omega)
      (fun o ho => by rw [held] at ho; cases ho)
  | cons open_ outer =>
    have first := holes open_ (by rw [held]; exact List.mem_cons_self)
    have rest : ∀ o ∈ outer, 0 ≤ o.«open» ∧ o.«open» ≤ st.«at» + 1 := fun o ho => by
      have := holes o (by rw [held]; exact List.mem_cons_of_mem _ ho); omega
    have up := add_is open_.«open» 1 (by omega) (by omega)
    have down := sub_is open_.«open» 1 (by omega) (by omega)
    dsimp only
    by_cases opening : content = text "{"
    · rw [if_pos (beq_iff_eq.mpr opening)]
      simp only [up, one, lift_pure, pure_bind, bind_pure, List.singleton_append]
      refine push _ (fun o ho => ?_)
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨by show (0 : Int) ≤ open_.«open» + 1; omega, by show open_.«open» + 1 ≤ st.«at» + 1; omega⟩
      · exact rest o ho
    rw [if_neg (fun c => opening (beq_iff_eq.mp c))]
    by_cases deep : open_.«open» > 0
    · simp only [deep, decide_true, if_true, down, one, lift_pure, pure_bind, bind_pure, List.singleton_append]
      refine push _ (fun o ho => ?_)
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨by show (0 : Int) ≤ open_.«open» - 1; omega, by show open_.«open» - 1 ≤ st.«at» + 1; omega⟩
      · exact rest o ho
    simp only [deep, decide_false, Bool.false_eq_true, if_false, one, added_is, grown, lift_pure, pure_bind,
      bind_pure]
    have next : ∀ (more : List Token) (touching : Bool), (more.length : Int) ≤ st.«tokens».length + 1 →
        Good s («record at holes line tokens touching».mk (st.«at» + 1) outer st.«line» more touching) :=
      fun more touching count =>
        ⟨by simp; omega, by simp; omega, by simpa using line_low, by simp; omega, by simp; omega,
          fun o ho => rest o ho⟩
    repeat' split
    · exact (ih _ (next _ _ (by simp)) (by show st.«at» < st.«at» + 1; omega)).2.2.1
    · exact (ih _ (next _ _ (by simp)) (by show st.«at» < st.«at» + 1; omega)).2.2.2
    · exact (ih _ (next _ _ (by simp)) (by show st.«at» < st.«at» + 1; omega)).2.1

theorem scanSymbol_fine (st : S) (good : Good s st) (ih : Further h s st.«at»)
    (inside : st.«at» < s.length) : Fine («lexer».«scanSymbol» h s st) := by
  have short' := short
  unfold Short at short'
  have good' := good
  obtain ⟨low, high, line_low, line_high, tokens, holes⟩ := good
  have one := add_is st.«at» 1 (by omega) (by omega)
  have two := add_is st.«at» 2 (by omega) (by omega)
  have three := add_is st.«at» 3 (by omega) (by omega)
  have push : ∀ kind content e, st.«at» < e → e ≤ s.length → Fine («lexer».«push» h s st kind content e) :=
    fun kind content e past top =>
      push_fine h fails s short _ ih _ _ _ _ past (by omega) (by omega) line_low (by omega) (by omega)
        (fun o ho => by have := holes o ho; omega)
  have first := sliceOr_is s (by omega) st.«at» 3 low (by omega) (by omega) (by omega)
  have second := sliceOr_is s (by omega) st.«at» 2 low (by omega) (by omega) (by omega)
  have cut := slice_is s st.«at» (st.«at» + 1) low (by omega) (by omega)
  rw [«lexer».«scanSymbol».eq_def]
  simp only [first, lift_pure, pure_bind]
  by_cases dots : ((if (s.length : Int) < st.«at» + 3 then text ""
      else (s.drop st.«at».toNat).take (3 : Int).toNat) == text "...") = true
  · have fits : ¬ (s.length : Int) < st.«at» + 3 := fun c => by
      rw [if_pos c] at dots
      exact absurd (beq_iff_eq.mp dots) (by with_unfolding_all decide)
    rw [if_pos dots]
    simp only [three, lift_pure, pure_bind, bind_pure]
    exact push _ _ _ (by omega) (by omega)
  rw [if_neg dots]
  simp only [second, lift_pure, pure_bind]
  by_cases pair : List.contains ([text "=>"] ++ [text "|>"] ++ [text "=="] ++ [text "!="] ++ [text "<="] ++
      [text ">="] ++ [text "&&"] ++ [text "||"]) (if (s.length : Int) < st.«at» + 2 then text ""
      else (s.drop st.«at».toNat).take (2 : Int).toNat) = true
  · have fits : ¬ (s.length : Int) < st.«at» + 2 := fun c => by
      rw [if_pos c] at pair
      exact absurd pair (by with_unfolding_all decide)
    rw [if_pos pair]
    simp only [two, lift_pure, pure_bind, bind_pure]
    exact push _ _ _ (by omega) (by omega)
  rw [if_neg pair]
  simp only [one, cut, lift_pure, pure_bind]
  generalize (s.drop st.«at».toNat).take (st.«at» + 1 - st.«at»).toNat = c
  by_cases tick : (c == text "`") = true
  · have next : ∀ (more : List Token), (more.length : Int) ≤ st.«tokens».length + 1 →
        Good s («record at holes line tokens touching».mk (st.«at» + 1) st.«holes» st.«line» more true) :=
      fun more count =>
        ⟨by simp; omega, by simp; omega, by simpa using line_low, by simp; omega, by simp; omega,
          fun o ho => by have := holes o ho; simp; omega⟩
    have later : st.«at» < st.«at» + 1 := by omega
    obtain ⟨html, hh⟩ := followsHtml_is st.«tokens» (by omega)
    rw [if_pos tick]
    cases touching : st.«touching» <;> cases html <;>
      simp only [touching, added_is, grown, hh, lift_pure, pure_bind, bind_pure, Bool.false_eq_true, if_false,
        if_true] <;>
      first
        | exact (ih _ (next _ (by simp)) later).2.1
        | exact (ih _ (next _ (by simp)) later).2.2.1
  rw [if_neg tick]
  have brace := scanBrace_fine h fails s short st good' ih c inside
  by_cases opening : (c == text "{") = true
  · simp only [opening, if_true, pure_bind, bind_pure]
    exact brace
  by_cases closing : (c == text "}") = true
  · simp only [opening, closing, Bool.false_eq_true, if_false, if_true, pure_bind, bind_pure]
    exact brace
  simp only [opening, closing, Bool.false_eq_true, if_false, pure_bind]
  obtain ⟨reads, hr⟩ := readsElement_is st.«tokens» (by omega)
  by_cases single : List.contains ([text "("] ++ [text ")"] ++ [text "["] ++ [text "]"] ++ [text "<"] ++
      [text ">"] ++ [text ","] ++ [text ";"] ++ [text ":"] ++ [text "."] ++ [text "="] ++ [text "|"] ++
      [text "+"] ++ [text "-"] ++ [text "*"] ++ [text "/"] ++ [text "%"] ++ [text "!"] ++ [text "_"]) c = true
  · simp only [single, Bool.not_true, Bool.false_eq_true, if_false, pure_bind]
    by_cases bracket : (c == text "[") = true <;> cases touching : st.«touching» <;> cases reads <;>
      simp only [bracket, touching, hr, lift_pure, pure_bind, bind_pure, Bool.false_eq_true, if_false, if_true] <;>
      exact push _ _ _ (by omega) (by omega)
  · simp only [single, Bool.not_false, if_true]
    first | exact ends_fail h fails _ _ _ _ | exact ends_stopped h fails _ _ _

theorem scan_fine (st : S) (good : Good s st) (ih : Further h s st.«at») : Fine («lexer».«scan» h s st) := by
  have short' := short
  unfold Short at short'
  have good' := good
  obtain ⟨low, high, line_low, line_high, tokens, holes⟩ := good
  have size : Trellis.length s = (s.length : Int) := rfl
  rw [«lexer».«scan».eq_def]
  by_cases past : st.«at» ≥ (s.length : Int)
  · simp only [size, past, decide_true, if_true]
    exact ends_pure _ _ trivial
  have inside : st.«at» < s.length := by omega
  have one := add_is st.«at» 1 (by omega) (by omega)
  have bump := add_is st.«line» 1 (by omega) (by omega)
  simp only [size, past, decide_false, Bool.false_eq_true, if_false, byteAt_is s _ low inside, lift_pure,
    pure_bind]
  -- going on, further along
  have on : ∀ (e line : Int), st.«at» < e → e ≤ s.length → 0 ≤ line → line ≤ e + 1 →
      Fine («lexer».«scan» h s («record at holes line tokens touching».mk e st.«holes» line st.«tokens» false)) := by
    intro e line past' top l0 l1
    refine (ih _ ⟨by simp; omega, by simp; omega, l0, l1, by simp; omega, ?_⟩ past').1
    intro o ho
    have := holes o ho; simp; omega
  by_cases c10 : byte s st.«at» = 10
  · simp [c10, one, bump, lift_pure]
    exact on _ _ (by omega) (by omega) (by omega) (by omega)
  by_cases blank : byte s st.«at» = 32 ∨ byte s st.«at» = 9 ∨ byte s st.«at» = 13
  · rcases blank with b | b | b <;> simp [b, one, lift_pure] <;>
      exact on _ _ (by omega) (by omega) line_low (by omega)
  have c32 : byte s st.«at» ≠ 32 := fun c => blank (.inl c)
  have c9 : byte s st.«at» ≠ 9 := fun c => blank (.inr (.inl c))
  have c13 : byte s st.«at» ≠ 13 := fun c => blank (.inr (.inr c))
  by_cases c47 : byte s st.«at» = 47
  · by_cases comment : byte s (st.«at» + 1) = 47
    · obtain ⟨e, he, le, top, more⟩ := endOfLine_is s short st.«at» low (by omega)
      have past' := more (by omega) (by omega)
      simp [c47, comment, one, byteOr_is s (st.«at» + 1) (by omega), he, lift_pure]
      exact on _ _ past' (by omega) line_low (by omega)
    · simp [c47, comment, one, byteOr_is s (st.«at» + 1) (by omega), isDigit_is, isLower_is, isUpper_is, lift_pure]
      exact scanSymbol_fine h fails s short st good' ih inside
  by_cases digit : 48 ≤ byte s st.«at» ∧ byte s st.«at» ≤ 57
  · simp [c10, c32, c9, c13, c47, digit, isDigit_is, lift_pure]
    exact scanNumber_fine h fails s short st good' ih digit
  by_cases quote : byte s st.«at» = 34
  · simp [quote, isDigit_is, lift_pure]
    exact scanString_fine h fails s short st good' ih quote
  by_cases small : 97 ≤ byte s st.«at» ∧ byte s st.«at» ≤ 122
  · simp [c10, c32, c9, c13, c47, digit, quote, small, isDigit_is, isLower_is, isUpper_is, lift_pure]
    exact scanName_fine h fails s short st good' ih (.inl small)
  by_cases big : 65 ≤ byte s st.«at» ∧ byte s st.«at» ≤ 90
  · simp [c10, c32, c9, c13, c47, digit, quote, small, big, isDigit_is, isLower_is, isUpper_is, lift_pure]
    exact scanName_fine h fails s short st good' ih (.inr big)
  simp [c10, c32, c9, c13, c47, digit, quote, small, big, isDigit_is, isLower_is, isUpper_is, lift_pure]
  exact scanSymbol_fine h fails s short st good' ih inside

theorem all_fine (st : S) (good : Good s st) :
    Fine («lexer».«scan» h s st) ∧ Fine («lexer».«scanTemplate» h s st) ∧
      Fine («lexer».«scanContent» h s st) ∧ Fine («lexer».«scanTag» h s st) := by
  induction n : ((s.length : Int) + 2 - st.«at»).toNat using Nat.strongRecOn generalizing st with
  | _ k ih =>
    have further : Further h s st.«at» := fun next good' past => by
      have := good'.high
      exact ih _ (by omega) next good' rfl
    exact ⟨scan_fine h fails s short st good further, scanTemplate_fine h fails s short st good further,
      scanContent_fine h fails s short st good further, scanTag_fine h fails s short st good further⟩

end

/-- The lexer gives tokens or an error: it does not stop part way. -/
theorem lexes (source : Text) (short : Short source) : ∃ r, «lexer».«tokenize» source = some (.ok r) := by
  unfold «lexer».«tokenize» Trellis.run Trellis.handling
  simp only [pure_bind]
  generalize failing : (⟨fun line_ message_ => throw (Trellis.Why.raised (Sum.inr (Sum.inl (line_, (message_, ())))))⟩ :
    «lexer».«Fail».Ops (Unit × Unit) (Empty ⊕ ((Int × (Text × Unit)) ⊕ Empty))) = handler
  have fails : Fails handler := by
    intro line message s
    subst failing
    exact ⟨_, rfl⟩
  have start : Good source («record at holes line tokens touching».mk 0 [] 1 [] false) :=
    ⟨by simp, by simp; omega, by simp, by simp, by simp, fun o ho => by cases ho⟩
  have scanned := (all_fine handler fails source short _ start).1 ((), ())
  have body : ∀ {α β : Type} (f : α → β) (x : Trellis.E (Unit × Unit) (Empty ⊕ ((Int × (Text × Unit)) ⊕ Empty)) α),
      (x >>= fun v => pure (f v)).run ((), ()) = (x.run ((), ())).bind (fun r => some (r.1.map f, r.2)) := by
    intro α β f x
    show Option.bind (x.run ((), ())) _ = _
    congr 1
    funext r
    obtain ⟨r, t⟩ := r
    cases r <;> rfl
  rcases scanned with ⟨v, hv, _⟩ | ⟨w, hw⟩
  · have ran := body (fun x => «errors».«Result».«Ok» x) («lexer».«scan» handler source
      («record at holes line tokens touching».mk 0 [] 1 [] false))
    rw [hv] at ran
    unfold ExceptT.run at ran
    unfold ExceptT.mk ExceptT.run
    dsimp only
    rw [ran]
    exact ⟨_, rfl⟩
  · have ran := body (fun x => «errors».«Result».«Ok» x) («lexer».«scan» handler source
      («record at holes line tokens touching».mk 0 [] 1 [] false))
    rw [hw] at ran
    unfold ExceptT.run at ran
    unfold ExceptT.mk ExceptT.run
    dsimp only
    rw [ran]
    rcases w with e | p | e
    · exact e.elim
    · exact ⟨_, rfl⟩
    · exact e.elim

theorem Proof.«claims».«lexingFinishes».always : Claim.«claims».«lexingFinishes».always := by
  intro source
  have size : Trellis.length source = (source.length : Int) := rfl
  unfold «claims».«lexingFinishes»
  by_cases long : (source.length : Int) > 1000000000
  · simp [size, long, pure_ok]
  have short : Short source := by unfold Short; omega
  have lexed : ∃ r, «lexer».«tokenize» source = some (.ok r) := lexes source short
  obtain ⟨r, hr⟩ := lexed
  simp only [size, long, decide_false, Bool.false_eq_true, if_false, pure_bind, hr, ok_bind]
  cases r <;> simp [pure_ok]
