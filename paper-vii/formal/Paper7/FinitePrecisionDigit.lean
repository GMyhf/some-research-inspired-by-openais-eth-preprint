import Paper7.FinitePrecisionPath
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Factorization

/-! The exact final-quotient price and a weighted-path lower bound for a
genuine numeric digit, on every interval that contains its first change. -/

namespace Paper7.FinitePrecision

theorem choose_power_two_digit (n j : ℕ) :
    n.choose (2^j) ≡ (n.testBit j).toNat [MOD 2] := by
  have h (m e : ℕ) : m.choose (2^e) ≡ m / 2^e [MOD 2] := by
    induction e generalizing m with
    | zero => simp [Nat.ModEq]
    | succ e ih =>
      have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := m) (k := 2^(e+1))
      rw [pow_succ] at hc
      simp only [Nat.mul_mod_left, Nat.choose_zero_right, Nat.mul_div_cancel _ (by decide : 0 < 2),
        one_mul] at hc
      have ht := hc.trans (ih (m/2))
      simpa only [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 2] using ht
  rw [Nat.toNat_testBit]
  exact (h n j).trans (Nat.mod_modEq _ _).symm

theorem factorial_valuation_two_power (j : ℕ) :
    (2^j : ℕ).factorial.factorization 2 = 2^j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_comm (2^j) 2, Nat.factorization_factorial_mul Nat.prime_two, ih]
    have h : 0 < 2^j := by positivity
    omega

/-- One independently supplied unsigned input in the interval [0,N). -/
abbrev UnaryBox (N : ℕ) := Box (fun _ : Unit => N)

def digitTable (N j : ℕ) (x : UnaryBox N) : ℤ := ((x ()).val.testBit j).toNat

theorem digit_terminal_price (N j : ℕ) (hN : 2^j < N) :
    terminalPrice 1 (digitTable N j) = 2^j - 1 := by
  let m : UnaryBox N := fun _ => ⟨2^j,hN⟩
  have he (x : UnaryBox N) : digitTable N j x ≡ ∏ i, binomial (x i) (m i) [ZMOD (2 : ℤ)^1] := by
    simpa [digitTable, m, binomial, Int.natCast_modEq_iff] using
      (Int.natCast_modEq_iff.mpr (choose_power_two_digit (x ()).val j)).symm
  rw [terminalPrice_congr he, binomial_terminal_price 1 (by decide) m]
  simp [m, factorialWeight, factorial_valuation_two_power]

/-- Every input through the first nonzero bit is required in this interval
model; precision, legal unit inversion and the actual quotient are explicit. -/
theorem least_digit_final_shift (N j : ℕ) (hN : 2^j < N) :
    IsLeast {a | WordTerminal 1 a (digitTable N j)} (2^j - 1) := by
  rw [← digit_terminal_price N j hN]
  exact least_word_terminal_exponent _ _

variable {ι : Type*} {side : ι → ℕ}

private theorem evaluateWord_congr (w : ℕ) (P : MvPolynomial ι ℤ) (x y : Box side)
    (hxy : ∀ i, ((x i).val : Word w) = ((y i).val : Word w)) :
    evaluateWord w P x = evaluateWord w P y := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [evaluateWord]
  | add p q hp hq => simpa [evaluateWord] using congrArg₂ (·+·) hp hq
  | mul_X p i hp => simpa [evaluateWord] using congrArg₂ (·*·) hp (hxy i)

/-- Any locally integral gate returns the same word on points in a common
cell whose normalized parameters agree modulo the returned width. -/
theorem local_cell_agreement {u w : ℕ} {f : Box side → Word w} (hf : Local u w f)
    (r last : ι → ℕ) (h : Fits side u r last) (x y : ClosedBox last)
    (hxy : ∀ i, ((x i).val : Word w) = ((y i).val : Word w)) :
    f (cellPoint u r last h x) = f (cellPoint u r last h y) := by
  obtain ⟨P,hP⟩ := wordGate_representation (hf r last h)
  simpa only [hP] using evaluateWord_congr w P x y hxy

/-- On all inputs through 2^j, the actual digit forces weighted path loss j. -/
theorem digit_path_lower {N j u : ℕ} (hN : 2^j < N)
    (h : PathGate (fun _ : Unit => N) u 1 (fun x => (digitTable N j x : Word 1))) : j ≤ u := by
  by_contra! hu
  let t := j-u
  have ht : 0 < t := by dsimp [t]; omega
  have hpow : 2^u * 2^t = 2^j := by rw [← pow_add]; congr 1; dsimp [t]; omega
  let r : Unit → ℕ := fun _ => 0
  let last : Unit → ℕ := fun _ => 2^t
  have hfit : Fits (fun _ : Unit => N) u r last := by
    intro i
    simpa only [r, last, Nat.zero_add, hpow] using hN
  let z : ClosedBox last := fun _ => 0
  let y : ClosedBox last := fun _ => Fin.last (2^t)
  have same (i : Unit) : ((z i).val : Word 1) = ((y i).val : Word 1) := by
    change (0 : ZMod 2) = ((2^t : ℕ) : ZMod 2)
    exact ((ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self _ (Nat.ne_of_gt ht))).symm
  have ho := local_cell_agreement (pathGate_local h) r last hfit z y same
  have h0 : (cellPoint u r last hfit z ()).val = 0 := by simp [cellPoint, r, z]
  have h1 : (cellPoint u r last hfit y ()).val = 2^j := by simpa [cellPoint, r, y] using hpow
  have hz0 : digitTable N j (cellPoint u r last hfit z) = 0 := by
    simp [digitTable, h0]
  have hz1 : digitTable N j (cellPoint u r last hfit y) = 1 := by
    simp [digitTable, h1]
  rw [hz0, hz1, Int.cast_zero, Int.cast_one] at ho
  exact (by decide : (0 : ZMod 2) ≠ 1) ho

theorem wordGate_path_zero {w : ℕ} {f : Box side → Word w} (hf : WordGate side w f) :
    PathGate side 0 w f := by
  induction hf with
  | input w i => exact PathGate.input w i
  | constant w z => exact PathGate.constant w z
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | reciprocal _ hu ih => exact ih.reciprocal hu
  | project hd _ ih => exact ih.project hd

/-- The lower bound is attained on the entire tested word interval by one
sufficiently wide quotient. This concerns weighted depth and charges no size. -/
theorem least_digit_path_weight (N j : ℕ) (hN : 2^j < N) :
    IsLeast {u | PathGate (fun _ : Unit => N) u 1 (fun x => (digitTable N j x : Word 1))} j := by
  constructor
  · obtain ⟨g, hg, h⟩ := (least_digit_final_shift N j hN).1
    have hweight : Nat.log 2 ((2^j-1)+1) = j := by
      rw [Nat.sub_one_add_one_eq_of_pos (by positivity), Nat.log_pow (by decide : 1 < 2)]
    have hshift := PathGate.shift (wordGate_path_zero hg) (fun x => (h x).1)
    rw [Nat.zero_add, hweight] at hshift
    exact (funext (fun x => (h x).2)) ▸ hshift
  · exact fun _ hu => digit_path_lower hN hu

#print axioms wordGate_path_zero
#print axioms least_digit_path_weight

#print axioms choose_power_two_digit
#print axioms factorial_valuation_two_power
#print axioms digit_terminal_price
#print axioms least_digit_final_shift
#print axioms local_cell_agreement
#print axioms digit_path_lower

end Paper7.FinitePrecision
