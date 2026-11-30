import Paper7.WordSimulationInverse
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A bit circuit finding the least set divisor bit, testing the lost numerator
bits, normalizing both representatives, and returning the canonical low-width
solution of modular division. A one-hot tag encodes the exact precision loss. -/

namespace Paper7.WordSimulation.Division

open scoped BigOperators

variable {I : Type}

def allZero : (n : ℕ) → (Fin n → I) → Block I Unit
  | 0, _ => .constant true
  | n+1, src => Block.combine (fun x y => !x && y) (Block.input (src 0))
      (allZero n fun j => src j.succ)

@[simp] theorem allZero_correct (n : ℕ) (src : Fin n → I) (a : I → Bool) :
    (allZero n src).run a () = decide (∀ j, a (src j) = false) := by
  induction n with
  | zero => simp [allZero, Block.run]
  | succ n ih =>
    simp only [allZero, Block.run_combine, Block.run_input, ih, Fin.forall_fin_succ]
    cases a (src 0) <;> simp

@[simp] theorem allZero_cost (n : ℕ) (src : Fin n → I) : (allZero n src).gates = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allZero, ih]

def low (v : Fin w) (j : Fin v.val) : Fin w := ⟨j, j.isLt.trans v.isLt⟩

def clearBelow (x : Word w) (v : Fin w) := ∀ i : Fin v.val, x (low v i) = false

/-- Exactly one flag is high for a nonzero divisor. -/
def firstMask (src : Fin w → I) : Block I (Fin w) :=
  Block.vector w fun v => Block.combine (· && ·) (Block.input (src v)) (allZero v.val (src ∘ low v))

@[simp] theorem firstMask_correct (src : Fin w → I) (a : I → Bool) (v : Fin w) :
    (firstMask src).run a v = true ↔ a (src v) = true ∧ clearBelow (a ∘ src) v := by
  simp [firstMask, clearBelow]

theorem firstMask_cost (src : Fin w → I) : (firstMask src).gates ≤ w*(w+2) := by
  simp only [firstMask, Block.gates_vector, Block.gates_combine, Block.gates_input,
    allZero_cost, Nat.zero_add]
  calc
    _ ≤ ∑ _v : Fin w, (w+2) := Finset.sum_le_sum fun v _ => by have := v.isLt; omega
    _ = _ := by simp

theorem first_unique {x : Word w} {i j : Fin w} (hi : x i = true ∧ clearBelow x i)
    (hj : x j = true ∧ clearBelow x j) : i = j := by
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hx := hj.2 ⟨i.val, h⟩
    change x i = false at hx
    simp [hi.1] at hx
  · have hx := hi.2 ⟨j.val, h⟩
    change x j = false at hx
    simp [hj.1] at hx

theorem exists_first {x : Word w} (h : ∃ j, x j = true) : ∃ v, x v = true ∧ clearBelow x v := by
  let s := Finset.univ.filter fun j => x j = true
  have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using h
  refine ⟨s.min' hs, (Finset.mem_filter.mp (Finset.min'_mem s hs)).2, ?_⟩
  intro i
  cases hx : x (low (s.min' hs) i) with
  | false => rfl
  | true =>
    have hm := Finset.min'_le s _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    have hi := i.isLt
    change (s.min' hs).val ≤ i.val at hm
    omega

/-- Select a single output bit using previously computed one-hot flags. -/
def select : (n : ℕ) → (Fin n → I) → (Fin n → Block I Unit) → Block I Unit
  | 0, _, _ => .constant false
  | n+1, flag, f => Block.combine (· || ·)
      (Block.combine (· && ·) (Block.input (flag 0)) (f 0))
      (select n (fun i => flag i.succ) (fun i => f i.succ))

theorem select_correct (n : ℕ) (flag : Fin n → I) (f : Fin n → Block I Unit) (a : I → Bool) :
    (select n flag f).run a () = true ↔ ∃ i, a (flag i) = true ∧ (f i).run a () = true := by
  induction n with
  | zero => simp [select, Block.run]
  | succ n ih => simp [select, ih, Fin.exists_fin_succ]

theorem select_cost (n b : ℕ) (flag : Fin n → I) (f : Fin n → Block I Unit)
    (h : ∀ i, (f i).gates ≤ b) : (select n flag f).gates ≤ 1+n*(b+2) := by
  induction n with
  | zero => simp [select, Block.gates]
  | succ n ih =>
    simp only [select, Block.gates_combine, Block.gates_input, Nat.zero_add]
    have h1 := ih (fun i => flag i.succ) (fun i => f i.succ) (fun i => h i.succ)
    have h2 := h 0
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem select_one (flag : Fin w → I) (f : Fin w → Block I Unit) (a : I → Bool) (v : Fin w)
    (h : ∀ i, a (flag i) = true ↔ i=v) : (select w flag f).run a () = (f v).run a () := by
  apply Bool.eq_iff_iff.mpr
  rw [select_correct]
  simp [h]

/-- Per-bit source at one fixed right-shift distance, with zero extension. -/
def shiftedBit (src : Fin w → I) (v j : Fin w) : Block I Unit :=
  if h : v.val+j.val < w then Block.input (src ⟨v.val+j.val, h⟩) else .constant false

theorem shiftedBit_correct (src : Fin w → I) (a : I → Bool) (v j : Fin w) :
    (shiftedBit src v j).run a () = (bitWord (a ∘ src) >>> v.val).getLsbD j := by
  rw [BitVec.getLsbD_ushiftRight]
  unfold shiftedBit
  split
  next h => exact (bitWord_digit (a ∘ src) ⟨v.val+j.val,h⟩).symm
  next h => exact (BitVec.getLsbD_of_ge (bitWord (a ∘ src)) _ (Nat.le_of_not_gt h)).symm

def shiftWord (src flag : Fin w → I) : Block I (Fin w) :=
  Block.vector w fun j => select w flag (fun v => shiftedBit src v j)

theorem shiftWord_correct (src flag : Fin w → I) (a : I → Bool) (v : Fin w)
    (h : ∀ i, a (flag i) = true ↔ i=v) :
    (shiftWord src flag).run a = bits (bitWord (a ∘ src) >>> v.val) := by
  funext j
  rw [shiftWord, Block.run_vector, select_one _ _ _ _ h, shiftedBit_correct]
  rfl

theorem shiftWord_cost (src flag : Fin w → I) : (shiftWord src flag).gates ≤ w*(1+3*w) := by
  rw [shiftWord, Block.gates_vector]
  calc
    _ ≤ ∑ _j : Fin w, (1+w*(1+2)) := Finset.sum_le_sum fun j _ => select_cost _ 1 _ _ (fun v => by
      dsimp only [shiftedBit]
      split
      · exact Nat.zero_le 1
      · exact le_rfl)
    _ = _ := by simp [Nat.mul_comm]

/-- Output ports consist of successful division, the exact lost-width tag,
and a full-width zero-extended representative of the variable-width quotient. -/
inductive ResultPort (w : ℕ) where
  | valid
  | loss (v : Fin w)
  | value (j : Fin w)

/-- Low-width validity during exact division. It can fail even with a nonzero divisor. -/
def validBlock (num flag : Fin w → I) : Block I Unit :=
  select w flag fun v => allZero v.val (num ∘ low v)

theorem validBlock_cost (num flag : Fin w → I) : (validBlock num flag).gates ≤ 1+w*(w+1+2) := by
  apply select_cost
  intro v
  rw [allZero_cost]
  omega

def maskBlock (flag : Fin w → I) : Block I (Fin w) :=
  Block.vector w fun j => select w flag fun v => .constant (decide (v.val+j.val<w))

theorem maskBlock_correct (flag : Fin w → I) (a : I → Bool) (v j : Fin w)
    (h : ∀ i, a (flag i) = true ↔ i=v) :
    (maskBlock flag).run a j = decide (v.val+j.val < w) := by
  rw [maskBlock, Block.run_vector, select_one _ _ _ _ h]
  rfl

theorem maskBlock_cost (flag : Fin w → I) : (maskBlock flag).gates ≤ w*(1+3*w) := by
  rw [maskBlock, Block.gates_vector]
  calc
    _ ≤ ∑ _j : Fin w, (1+w*(1+2)) := Finset.sum_le_sum fun _ _ => select_cost _ 1 _ _ (fun _ => le_rfl)
    _ = _ := by simp [Nat.mul_comm]

def quotientRaw (num den flag : Fin w → I) : Block I (Fin w) :=
  RingOp.mul.join (shiftWord num flag) (.seq (shiftWord den flag) (inverseCircuit w (Nat.clog 2 w)))

def quotientValue (a d : BitVec w) (v : ℕ) : BitVec w :=
  (a >>> v) * newtonValue (d >>> v) (Nat.clog 2 w)

theorem quotientRaw_correct (num den flag : Fin w → I) (a : I → Bool) (v : Fin w)
    (h : ∀ i, a (flag i) = true ↔ i=v) :
    (quotientRaw num den flag).run a = bits (quotientValue (bitWord (a ∘ num)) (bitWord (a ∘ den)) v) := by
  rw [quotientRaw, RingOp.join_correct, shiftWord_correct _ _ _ _ h]
  simp only [Block.run, shiftWord_correct _ _ _ _ h, inverseCircuit_correct, bitWord_bits]
  rfl

def andWords (l r : Fin w → I) : Block I (Fin w) := Block.vector w fun i => .binary (· && ·) (l i) (r i)

@[simp] theorem andWords_correct (l r : Fin w → I) (a : I → Bool) (j : Fin w) :
    (andWords l r).run a j = (a (l j) && a (r j)) := by rw [andWords, Block.run_vector]; rfl

@[simp] theorem andWords_cost (l r : Fin w → I) : (andWords l r).gates = w := by simp [andWords, Block.gates]

def assemble (num den flag : Fin w → I) : Block I (ResultPort w) :=
  let q := Block.seq (.fork (maskBlock flag) (quotientRaw num den flag)) (andWords Sum.inl Sum.inr)
  (Block.fork (Block.fork (validBlock num flag) (.wire flag)) q).project fun
    | .valid => .inl (.inl ()) | .loss v => .inl (.inr v) | .value j => .inr j

def divide (num den : Fin w → I) : Block I (ResultPort w) :=
  (firstMask den).thread (assemble (Sum.inl ∘ num) (Sum.inl ∘ den) Sum.inr)

theorem flagged {a : I → Bool} {den : Fin w → I} {v : Fin w}
    (h : a (den v) = true ∧ clearBelow (a ∘ den) v) (i : Fin w) :
    (firstMask den).run a i = true ↔ i=v := by
  rw [firstMask_correct]
  exact ⟨fun h' => first_unique (x := a ∘ den) h' h, fun e => e.symm ▸ h⟩

/-- Bit-by-bit exact semantics at its genuine first nonzero divisor bit. -/
theorem divide_outputs (num den : Fin w → I) (a : I → Bool) (v : Fin w)
    (hv : a (den v) = true ∧ clearBelow (a ∘ den) v) :
    ((divide num den).run a .valid = true ↔ clearBelow (a ∘ num) v) ∧
    (∀ i, (divide num den).run a (.loss i) = true ↔ i=v) ∧
    (∀ j, (divide num den).run a (.value j) = (decide (v.val+j.val<w) &&
      (quotientValue (bitWord (a ∘ num)) (bitWord (a ∘ den)) v).getLsbD j)) := by
  let ext := Sum.elim a ((firstMask den).run a)
  have hflag : ∀ i, ext (Sum.inr i) = true ↔ i=v := flagged hv
  constructor
  · change (validBlock (Sum.inl ∘ num) Sum.inr).run ext () = true ↔ _
    rw [validBlock, select_one _ _ _ _ hflag, allZero_correct, decide_eq_true_eq]
    rfl
  constructor
  · exact flagged hv
  · intro j
    change (andWords Sum.inl Sum.inr).run (Sum.elim ((maskBlock Sum.inr).run ext)
      ((quotientRaw (Sum.inl ∘ num) (Sum.inl ∘ den) Sum.inr).run ext)) j = _
    rw [andWords_correct]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [maskBlock_correct _ _ _ _ hflag, quotientRaw_correct _ _ _ _ _ hflag]
    rfl

theorem zero_divisor_rejected (num den : Fin w → I) (a : I → Bool) (hz : ∀ i, a (den i) = false) :
    (divide num den).run a .valid = false ∧ ∀ i, (divide num den).run a (.loss i) = false := by
  have hmask (i : Fin w) : (firstMask den).run a i = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have hh := (firstMask_correct den a i).mp hit
    simp [hz i] at hh
  refine ⟨?_, hmask⟩
  change (select w Sum.inr _).run (Sum.elim a ((firstMask den).run a)) () = false
  apply Bool.eq_false_iff.mpr
  intro hx
  obtain ⟨i, hi, _⟩ := (select_correct ..).mp hx
  change (firstMask den).run a i = true at hi
  simp [hmask i] at hi

theorem divide_cost (num den : Fin w → I) :
    (divide num den).gates ≤ 120*(w+1)^2*(Nat.clog 2 w+1) := by
  let n : Fin w → I ⊕ Fin w := Sum.inl ∘ num
  let d : Fin w → I ⊕ Fin w := Sum.inl ∘ den
  let f : Fin w → I ⊕ Fin w := Sum.inr
  let inv := inverseCircuit w (Nat.clog 2 w)
  have h1 := firstMask_cost den
  have h2 := validBlock_cost n f
  have h3 := maskBlock_cost f
  have h4 := shiftWord_cost n f
  have h5 := shiftWord_cost d f
  have h6 := inverseCircuit_cost w (Nat.clog 2 w)
  have h7 := RingOp.join_cost .mul (shiftWord n f) (Block.seq (shiftWord d f) inv)
  change (quotientRaw n d f).gates ≤ (shiftWord n f).gates+((shiftWord d f).gates+inv.gates)+
    (w+w+1)+(w+1)*(15*w) at h7
  change inv.gates ≤ _ at h6
  change ((firstMask den).thread (assemble n d f)).gates ≤ _
  simp only [Block.gates_thread, assemble, Block.gates_project, Block.gates, andWords_cost]
  nlinarith [Nat.zero_le (Nat.clog 2 w * (w+1)^2)]

/-- The bit test for exact divisibility is equivalent to natural divisibility
of the canonical representative. -/
theorem clearBelow_iff (x : Word w) (v : Fin w) :
    clearBelow x v ↔ 2^v.val ∣ (bitWord x).toNat := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have hd (i : Fin w) : (bitWord x).toNat.testBit i.val = x i := bitWord_digit x i
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < v.val
    · have hx := h ⟨j, hj⟩
      have he := hd (low v ⟨j, hj⟩)
      change (bitWord x).toNat.testBit j = _ at he
      simp [hj, he, hx]
    · simp [hj]
  · intro h i
    have he := congrArg (fun m : ℕ => m.testBit i.val) h
    simp only [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and, Nat.zero_testBit] at he
    exact (hd (low v i)).symm.trans he

theorem odd_after_shift (x : Word w) (v : Fin w) (h : x v = true) :
    ((bitWord x) >>> v.val).toNat % 2 = 1 := by
  rw [Nat.mod_two_eq_one_iff_testBit_zero]
  change ((bitWord x) >>> v.val).getLsbD 0 = true
  rw [BitVec.getLsbD_ushiftRight, Nat.add_zero, bitWord_digit, h]

/-- Canonical finite-precision output of the concrete circuit. -/
def returned (num den : Fin w → I) (a : I → Bool) : BitVec w :=
  bitWord (fun j => (divide num den).run a (.value j))

theorem returned_word (num den : Fin w → I) (a : I → Bool) (v : Fin w)
    (hv : a (den v) = true ∧ clearBelow (a ∘ den) v) :
    returned num den a = ((quotientValue (bitWord (a ∘ num)) (bitWord (a ∘ den)) v).setWidth
      (w-v.val)).setWidth w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := (divide_outputs num den a v hv).2.2 ⟨i, hi⟩
  unfold returned
  simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
  change (bitWord _).getLsbD (⟨i,hi⟩ : Fin w).val = _
  rw [bitWord_digit]
  have he : v.val+i < w ↔ i < w-v.val := by omega
  simpa only [he] using h

theorem returned_value (num den : Fin w → I) (a : I → Bool) (v : Fin w)
    (hv : a (den v) = true ∧ clearBelow (a ∘ den) v) :
    (returned num den a).toNat = (quotientValue (bitWord (a ∘ num)) (bitWord (a ∘ den)) v).toNat % 2^(w-v.val) := by
  rw [returned_word _ _ _ _ hv, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem word_mul_congruence (x y : BitVec w) : (x*y).toNat ≡ x.toNat*y.toNat [MOD 2^w] := by
  rw [BitVec.toNat_mul]
  apply Nat.mod_modEq

/-- Full modular equation and uniqueness after loss of exactly v bits. The
candidate ranges over naturals and the equation is evaluated at the original
width. Exactly the successful inputs satisfy the required divisibility. -/
theorem exact_division (num den : Fin w → I) (a : I → Bool) (v : Fin w)
    (hv : a (den v) = true ∧ clearBelow (a ∘ den) v) :
    let A := (bitWord (a ∘ num)).toNat
    let D := (bitWord (a ∘ den)).toNat
    let Q := (returned num den a).toNat
    ((divide num den).run a .valid = true ↔ 2^v.val ∣ A) ∧
      Q < 2^(w-v.val) ∧
      ((divide num den).run a .valid = true →
        D*Q ≡ A [MOD 2^w] ∧ ∀ r, r < 2^(w-v.val) → D*r ≡ A [MOD 2^w] → r=Q) := by
  let A := bitWord (a ∘ num)
  let D := bitWord (a ∘ den)
  let S := 2^v.val
  let M := 2^(w-v.val)
  let ap := A >>> v.val
  let dp := D >>> v.val
  let inv := newtonValue dp (Nat.clog 2 w)
  let Q := (returned num den a).toNat
  have hsize : S*M = 2^w := by rw [← pow_add, Nat.add_sub_of_le v.isLt.le]
  have hMs : M ∣ 2^w := hsize ▸ dvd_mul_left _ _
  have hfare := (divide_outputs _ _ _ _ hv).1.trans (clearBelow_iff (a ∘ num) v)
  have hQ : Q = (ap*inv).toNat % M := returned_value _ _ _ _ hv
  have hQlt : Q < M := hQ ▸ Nat.mod_lt _ (by dsimp [M]; positivity)
  refine ⟨hfare, hQlt, ?_⟩
  intro hvalid
  have hA : S*ap.toNat = A.toNat := by
    change 2^v.val*(A >>> v.val).toNat = A.toNat
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel' (hfare.mp hvalid)]
  have hD : S*dp.toNat = D.toNat := by
    change 2^v.val*(D >>> v.val).toNat = D.toNat
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel' ((clearBelow_iff _ v).mp hv.2)]
  have hu : dp*inv = 1 := odd_newton_inverse dp (odd_after_shift (a ∘ den) v hv.1)
  have huword : dp.toNat*inv.toNat ≡ 1 [MOD M] := by
    apply Nat.ModEq.of_dvd hMs
    have hh := (word_mul_congruence dp inv).symm
    rw [hu] at hh
    exact hh.trans (by simp [Nat.ModEq])
  have hQeq : Q ≡ ap.toNat*inv.toNat [MOD M] := by
    rw [hQ]
    exact (Nat.mod_modEq _ _).trans ((word_mul_congruence ap inv).of_dvd hMs)
  have hsolve : dp.toNat*Q ≡ ap.toNat [MOD M] := by
    calc
      _ ≡ dp.toNat*(ap.toNat*inv.toNat) [MOD M] := hQeq.mul_left _
      _ = ap.toNat*(dp.toNat*inv.toNat) := by ring
      _ ≡ ap.toNat*1 [MOD M] := huword.mul_left _
      _ = _ := Nat.mul_one _
  have hfull := hsolve.mul_left' S
  rw [← Nat.mul_assoc, hD, hA, hsize] at hfull
  refine ⟨hfull, ?_⟩
  intro r hr hreq
  change D.toNat*r ≡ A.toNat [MOD 2^w] at hreq
  rw [← hD, ← hA, ← hsize, Nat.mul_assoc] at hreq
  have hreduced := Nat.ModEq.mul_left_cancel' (by dsimp [S]; positivity : S ≠ 0) hreq
  have hre : r ≡ Q [MOD M] := by
    calc
      r = 1*r := (Nat.one_mul _).symm
      _ ≡ (dp.toNat*inv.toNat)*r [MOD M] := huword.symm.mul_right _
      _ = (dp.toNat*r)*inv.toNat := by ring
      _ ≡ ap.toNat*inv.toNat [MOD M] := hreduced.mul_right _
      _ ≡ Q [MOD M] := hQeq.symm
  exact hre.eq_of_lt_of_lt hr hQlt

/-- Every nonzero representative has a unique selected loss. A valid quotient
exists exactly when the original congruence has a solution; the concrete
returned word is then its only representative below the retained modulus. -/
theorem exact_division_simulation (num den : Fin w → I) (a : I → Bool)
    (hnz : (bitWord (a ∘ den)).toNat ≠ 0) :
    ∃ v : Fin w, (∀ j, (divide num den).run a (.loss j) = true ↔ j=v) ∧
      ((divide num den).run a .valid = true ↔ ∃ r : ℕ,
        (bitWord (a ∘ den)).toNat*r ≡ (bitWord (a ∘ num)).toNat [MOD 2^w]) ∧
      ((divide num den).run a .valid = true → ∀ r : ℕ, r < 2^(w-v.val) →
        ((bitWord (a ∘ den)).toNat*r ≡ (bitWord (a ∘ num)).toNat [MOD 2^w] ↔
          r=(returned num den a).toNat)) ∧ (returned num den a).toNat < 2^(w-v.val) := by
  classical
  have hasBit : ∃ j, a (den j) = true := by
    by_contra! h
    apply hnz
    have hD : bitWord (a ∘ den) = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      change _ = (0#w).getLsbD i
      rw [BitVec.getLsbD_zero]
      exact (bitWord_digit (a ∘ den) ⟨i,hi⟩).trans (by simpa using h ⟨i,hi⟩)
    rw [hD]
    exact BitVec.toNat_zero
  obtain ⟨v, hv⟩ := exists_first (x := a ∘ den) hasBit
  obtain ⟨hval, hlt, hsol⟩ := exact_division num den a v hv
  refine ⟨v, (divide_outputs num den a v hv).2.1, ⟨fun h => ⟨_, (hsol h).1⟩, ?_⟩, ?_, hlt⟩
  · rintro ⟨r, hr⟩
    apply hval.mpr
    have hD := (clearBelow_iff (a ∘ den) v).mp hv.2
    have hS : 2^v.val ∣ 2^w := pow_dvd_pow 2 v.isLt.le
    have hzero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hD r)
    exact Nat.modEq_zero_iff_dvd.mp ((hr.of_dvd hS).symm.trans hzero)
  · intro hvalid r hr
    exact ⟨(hsol hvalid).2 r hr, fun h => h.symm ▸ (hsol hvalid).1⟩

end Paper7.WordSimulation.Division

#print axioms Paper7.WordSimulation.Division.first_unique
#print axioms Paper7.WordSimulation.Division.exists_first
#print axioms Paper7.WordSimulation.Division.divide_outputs
#print axioms Paper7.WordSimulation.Division.zero_divisor_rejected
#print axioms Paper7.WordSimulation.Division.divide_cost
#print axioms Paper7.WordSimulation.Division.clearBelow_iff
#print axioms Paper7.WordSimulation.Division.returned_value
#print axioms Paper7.WordSimulation.Division.exact_division
#print axioms Paper7.WordSimulation.Division.exact_division_simulation
