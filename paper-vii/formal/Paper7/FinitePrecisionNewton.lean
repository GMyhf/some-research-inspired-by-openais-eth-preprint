import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Integral polynomial tables and one terminal public division

A box is a product of independent initial segments. Its Newton transform is
the signed binomial matrix in every coordinate. The numerator in the terminal
division is an actual multivariate integer polynomial evaluated on the supplied
integer coordinates. Both directions below quantify over unrestricted degree.
-/

namespace Paper7.FinitePrecision

open scoped BigOperators
open Finset

/-- Binomial evaluation and the signed coefficients of a forward difference. -/
def binomial (x k : ℕ) : ℤ := x.choose k

def differenceWeight (k j : ℕ) : ℤ := (-1) ^ (k - j) * k.choose j

private theorem extend_sum {N n : ℕ} (hn : n ≤ N) (g : ℕ → ℤ)
    (hz : ∀ j, n ≤ j → g j = 0) :
    ∑ j ∈ range N, g j = ∑ j ∈ range n, g j := by
  symm
  exact Finset.sum_subset (Finset.range_mono hn) fun j _ hj =>
    hz j (by simpa using hj)

theorem difference_on_interval {N : ℕ} (k : Fin N) (f : ℕ → ℤ) :
    (∑ j : Fin N, differenceWeight k j * f j) =
      (fwdDiff (1 : ℕ))^[k.val] f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => differenceWeight k j * f j), fwdDiff_iter_eq_sum_shift]
  simpa only [nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, differenceWeight] using
    (extend_sum (show k.val + 1 ≤ N from k.isLt)
      (fun j => differenceWeight k j * f j)
      (fun j hj => by simp [differenceWeight, Nat.choose_eq_zero_of_lt (by omega : k.val < j)]))

private theorem reconstruct_on_interval {N : ℕ} (x : Fin N) (f : ℕ → ℤ) :
    (∑ k : Fin N, binomial x k * (fwdDiff (1 : ℕ))^[k.val] f 0) = f x := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) f x.val 0
  rw [Fin.sum_univ_eq_sum_range (fun k => binomial x k * (fwdDiff (1 : ℕ))^[k] f 0),
    extend_sum (show x.val + 1 ≤ N from x.isLt)]
  · simpa only [binomial, nsmul_eq_mul, mul_one, zero_add, Nat.cast_id] using h.symm
  · intro j hj
    simp [binomial, Nat.choose_eq_zero_of_lt (by omega : x.val < j)]

private theorem unary_reconstruction {N : ℕ} (x y : Fin N) :
    (∑ k : Fin N, binomial x k * differenceWeight k y) =
      if x = y then 1 else 0 := by
  classical
  let f : ℕ → ℤ := fun z => if z = y.val then 1 else 0
  have h (k : Fin N) : differenceWeight k y = (fwdDiff (1 : ℕ))^[k.val] f 0 := by
    rw [← difference_on_interval]
    have heq (j : Fin N) : f j = if j = y then 1 else 0 := by
      simp [f, Fin.ext_iff]
    simp [heq, mul_ite]
  simp_rw [h]
  rw [reconstruct_on_interval]
  simp [f, Fin.ext_iff]

private inductive FallingSpan : (ℕ → ℤ) → Prop
  | basis (k : ℕ) : FallingSpan (fun x => (x.descFactorial k : ℤ))
  | add {f g} : FallingSpan f → FallingSpan g → FallingSpan (fun x => f x + g x)
  | scale (b : ℤ) {f} : FallingSpan f → FallingSpan (fun x => b * f x)

private theorem FallingSpan.mulInput {f} (hf : FallingSpan f) :
    FallingSpan (fun x => f x * x) := by
  induction hf with
  | basis k =>
    convert FallingSpan.add (FallingSpan.basis (k+1))
      (FallingSpan.scale (k : ℤ) (FallingSpan.basis k)) using 1
    funext x
    rw [← descPochhammer_eval_eq_descFactorial ℤ x (k+1),
      ← descPochhammer_eval_eq_descFactorial ℤ x k, descPochhammer_succ_eval]
    simp only [descPochhammer_eval_eq_descFactorial]
    ring
  | add hf hg ihf ihg =>
    simpa only [add_mul] using FallingSpan.add ihf ihg
  | scale b hf ih =>
    simpa only [mul_assoc] using FallingSpan.scale b ih

private theorem powerFallingSpan (t : ℕ) :
    FallingSpan (fun x : ℕ => (x : ℤ)^t) := by
  induction t with
  | zero => simpa using FallingSpan.basis 0
  | succ t ih => simpa only [pow_succ] using ih.mulInput

private theorem factorial_dvd_difference {f} (hf : FallingSpan f) (k : ℕ) :
    (k.factorial : ℤ) ∣ (fwdDiff (1 : ℕ))^[k] f 0 := by
  induction hf with
  | basis j =>
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    change (k.factorial : ℤ) ∣
      (fwdDiff (1 : ℕ))^[k] ((j.factorial : ℤ) • (fun n : ℕ => (n.choose j : ℤ))) 0
    rw [fwdDiff_iter_const_smul, Pi.smul_apply, zsmul_eq_mul, fwdDiff_iter_choose_zero]
    split_ifs with he
    · subst j
      simp
    · simp
  | add hf hg ihf ihg =>
    change (k.factorial : ℤ) ∣ (fwdDiff (1 : ℕ))^[k] _ 0
    simpa only [← Pi.add_def, fwdDiff_iter_add, Pi.add_apply] using dvd_add ihf ihg
  | scale b hf ih =>
    change (k.factorial : ℤ) ∣
      (fwdDiff (1 : ℕ))^[k] (b • _) 0
    rw [fwdDiff_iter_const_smul, Pi.smul_apply, zsmul_eq_mul]
    exact dvd_mul_of_dvd_right ih _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent coordinates with public side lengths. -/
abbrev Box (side : ι → ℕ) := (i : ι) → Fin (side i)

variable {side : ι → ℕ}

/-- Mixed forward difference at the origin, calculated using the supplied table. -/
def mixedDifference (f : Box side → ℤ) (k : Box side) : ℤ :=
  ∑ x : Box side, (∏ i, differenceWeight (k i) (x i)) * f x

/-- The diagonal entry in the factorial evaluation basis. -/
def factorialWeight (k : Box side) : ℕ := ∏ i, (k i).val.factorial

private theorem kernel_reconstruction (x y : Box side) :
    (∑ k : Box side, (∏ i, binomial (x i) (k i)) *
      (∏ i, differenceWeight (k i) (y i))) = if x = y then 1 else 0 := by
  classical
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ι) (v : Fin (side i)) =>
    binomial (x i) v * differenceWeight v (y i))]
  simp_rw [unary_reconstruction]
  by_cases h : x = y
  · simp [h]
  · have hn : ∃ i, x i ≠ y i := by
      by_contra! H
      exact h (funext H)
    obtain ⟨i, hi⟩ := hn
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The tensor binomial interpolation formula holds on the complete box. -/
theorem mixed_reconstruction (f : Box side → ℤ) (x : Box side) :
    ∑ k : Box side, (∏ i, binomial (x i) (k i)) * mixedDifference f k = f x := by
  classical
  simp_rw [mixedDifference, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, kernel_reconstruction]
  simp

/-- Every genuine integer polynomial obeys the full mixed factorial constraint. -/
theorem factorial_dvd_polynomial_difference (P : MvPolynomial ι ℤ) (k : Box side) :
    (factorialWeight k : ℤ) ∣ mixedDifference
      (fun x => MvPolynomial.eval (fun i => ((x i).val : ℤ)) P) k := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have hv (x : Box side) : MvPolynomial.eval (fun i => ((x i).val : ℤ))
        (MvPolynomial.monomial u a) = a * ∏ i, ((x i).val : ℤ)^(u i) := by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
      simp
    simp only [mixedDifference, hv]
    have ht (x : Box side) : (∏ i, differenceWeight (k i) (x i)) *
        (a * ∏ i, ((x i).val : ℤ)^(u i)) =
        a * ∏ i, (differenceWeight (k i) (x i) * ((x i).val : ℤ)^(u i)) := by
      rw [Finset.prod_mul_distrib, mul_left_comm]
    simp_rw [ht]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (i : ι) (j : Fin (side i)) =>
      differenceWeight (k i) j * (j.val : ℤ)^(u i)), factorialWeight, Nat.cast_prod]
    apply dvd_mul_of_dvd_right
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    rw [difference_on_interval (k i) (fun j : ℕ => (j : ℤ)^(u i))]
    exact factorial_dvd_difference (powerFallingSpan (u i)) (k i).val
  | add p q hp hq =>
    simpa only [mixedDifference, map_add, mul_add, Finset.sum_add_distrib] using dvd_add hp hq

/-- An actual integer polynomial whose values are the mixed falling power. -/
noncomputable def fallingPolynomial (k : Box side) : MvPolynomial ι ℤ :=
  ∏ i, (descPochhammer ℤ (k i).val).eval₂ MvPolynomial.C (MvPolynomial.X i)

omit [DecidableEq ι] in
theorem eval_fallingPolynomial (x k : Box side) :
    MvPolynomial.eval (fun i => ((x i).val : ℤ)) (fallingPolynomial k) =
      (∏ i, binomial (x i) (k i)) * (factorialWeight k : ℤ) := by
  classical
  rw [fallingPolynomial, map_prod, factorialWeight, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval (fun i => ((x i).val : ℤ))).comp MvPolynomial.C = RingHom.id ℤ := by
    ext z
    simp
  rw [hc, MvPolynomial.eval_X]
  change (descPochhammer ℤ (k i).val).eval ((x i).val : ℤ) = _
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  simp [binomial, mul_comm]


private theorem sum_modEq {α : Type*} (s : Finset α) {m : ℤ} {f g : α → ℤ}
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD m]) :
    s.sum f ≡ s.sum g [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (by simp)).add (ih (fun y hy => h y (by simp [hy])))

theorem mixedDifference_modEq {m : ℤ} {f g : Box side → ℤ}
    (h : ∀ x, f x ≡ g x [ZMOD m]) (k : Box side) :
    mixedDifference f k ≡ mixedDifference g k [ZMOD m] :=
  sum_modEq _ (fun x _ => (h x).mul_left _)

theorem mixedDifference_scale (c : ℤ) (f : Box side → ℤ) (k : Box side) :
    mixedDifference (fun x => c * f x) k = c * mixedDifference f k := by
  simp only [mixedDifference, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Numerical agreement of an integral polynomial numerator with a scaled table. -/
def HasNumerator (scale modulus : ℤ) (f : Box side → ℤ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, ∀ x : Box side,
    MvPolynomial.eval (fun i => ((x i).val : ℤ)) P ≡ scale * f x [ZMOD modulus]

/-- Finite-box characterization at any modulus, including composite moduli.
Each scalar congruence is independent; an explicit falling-polynomial sum
realizes every soluble system. -/
theorem hasNumerator_iff (scale modulus : ℤ) (f : Box side → ℤ) :
    HasNumerator scale modulus f ↔
    ∀ k : Box side, ∃ b : ℤ, (factorialWeight k : ℤ) * b ≡
      scale * mixedDifference f k [ZMOD modulus] := by
  classical
  constructor
  · rintro ⟨P, hP⟩ k
    obtain ⟨b, hb⟩ := factorial_dvd_polynomial_difference P k
    refine ⟨b, ?_⟩
    rw [← hb, ← mixedDifference_scale]
    exact mixedDifference_modEq hP k
  · intro h
    choose b hb using h
    refine ⟨∑ k : Box side, MvPolynomial.C (b k) * fallingPolynomial k, ?_⟩
    intro x
    simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_fallingPolynomial]
    have hsum := sum_modEq (Finset.univ : Finset (Box side))
      (fun k _ => (hb k).mul_left (∏ i, binomial (x i) (k i)))
    have hL (k : Box side) : b k * ((∏ i, binomial (x i) (k i)) * (factorialWeight k : ℤ)) =
        (∏ i, binomial (x i) (k i)) * ((factorialWeight k : ℤ) * b k) := by ring
    have hR (k : Box side) :
        (∏ i, binomial (x i) (k i)) * (scale * mixedDifference f k) =
        scale * ((∏ i, binomial (x i) (k i)) * mixedDifference f k) := by ring
    simp_rw [hL]
    simpa only [hR, ← Finset.mul_sum, mixed_reconstruction] using hsum

/-- The final gate divides a divisible integer by its public power of two.
The quotient output is compared at precision p. -/
def Terminal (p a : ℕ) (f : Box side → ℤ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, ∀ x : Box side,
    let n := MvPolynomial.eval (fun i => ((x i).val : ℤ)) P
    (2 : ℤ)^a ∣ n ∧ n / 2^a ≡ f x [ZMOD (2 : ℤ)^p]

omit [Fintype ι] [DecidableEq ι] in
theorem terminal_iff_numerator (p a : ℕ) (f : Box side → ℤ) :
    Terminal p a f ↔ HasNumerator ((2 : ℤ)^a) ((2 : ℤ)^(a+p)) f := by
  have hpos : (0 : ℤ) < 2^a := by positivity
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P, fun x => ?_⟩
    obtain ⟨hd, hout⟩ := hP x
    have hh := Int.ModEq.mul_left' (c := (2 : ℤ)^a) hout
    simpa only [pow_add, Int.mul_ediv_cancel' hd] using hh
  · rintro ⟨P, hP⟩
    refine ⟨P, fun x => ?_⟩
    obtain ⟨b, hb⟩ := Int.modEq_iff_add_fac.mp (hP x).symm
    rw [pow_add] at hb
    have heq : MvPolynomial.eval (fun i => ((x i).val : ℤ)) P =
        2^a * (f x + 2^p * b) := by rw [hb]; ring
    dsimp only
    rw [heq, Int.mul_ediv_cancel_left _ hpos.ne']
    exact ⟨dvd_mul_right _ _, Int.modEq_add_fac_self⟩


private theorem integer_congruence_iff_gcd (d m z : ℕ) :
    (∃ b : ℤ, (d : ℤ) * b ≡ (z : ℤ) [ZMOD (m : ℤ)]) ↔ d.gcd m ∣ z := by
  constructor
  · rintro ⟨b, hb⟩
    have gd : (d.gcd m : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.gcd_dvd_left d m
    have gm : (d.gcd m : ℤ) ∣ (m : ℤ) := by exact_mod_cast Nat.gcd_dvd_right d m
    have ht := dvd_add (dvd_mul_of_dvd_left gd b) (gm.trans hb.dvd)
    apply Int.natCast_dvd_natCast.mp
    convert ht using 1
    ring
  · rintro ⟨u, rfl⟩
    refine ⟨Nat.gcdA d m * u, ?_⟩
    simpa only [Nat.cast_mul, mul_assoc] using (Int.gcd_a_modEq d m).mul_right (u : ℤ)

private theorem gcd_two_power {d : ℕ} (hd : d ≠ 0) (e : ℕ) :
    d.gcd (2^e) = 2 ^ min (d.factorization 2) e := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right d (2^e))
  have hf : (d.gcd (2^e)).factorization 2 = min (d.factorization 2) e := by
    rw [Nat.factorization_gcd hd (by positivity), Finsupp.inf_apply,
      Nat.factorization_pow_self Nat.prime_two]
  rw [hj, Nat.factorization_pow_self Nat.prime_two] at hf
  rw [hj, hf]

/-- The canonical nonnegative residue of the integer mixed difference. -/
def coefficientResidue (p : ℕ) (f : Box side → ℤ) (k : Box side) : ℕ :=
  (mixedDifference f k % (2 : ℤ)^p).toNat

private theorem coefficientResidue_cast (p : ℕ) (f : Box side → ℤ) (k : Box side) :
    (coefficientResidue p f k : ℤ) = mixedDifference f k % (2 : ℤ)^p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

private theorem coefficientResidue_lt (p : ℕ) (f : Box side → ℤ) (k : Box side) :
    coefficientResidue p f k < 2^p := by
  have ht := Int.emod_lt_of_pos (mixedDifference f k) (show (0 : ℤ) < 2^p by positivity)
  rw [← coefficientResidue_cast] at ht
  exact_mod_cast ht

omit [DecidableEq ι] in
private theorem factorialWeight_ne_zero (k : Box side) : factorialWeight k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.factorial_ne_zero (k i).val)

private theorem one_coefficient_iff (p a : ℕ) (f : Box side → ℤ) (k : Box side) :
    (∃ b : ℤ, (factorialWeight k : ℤ) * b ≡
        2^a * mixedDifference f k [ZMOD (2 : ℤ)^(a+p)]) ↔
    coefficientResidue p f k = 0 ∨
      (factorialWeight k).factorization 2 ≤ a + (coefficientResidue p f k).factorization 2 := by
  let c := coefficientResidue p f k
  have hcmod : (c : ℤ) ≡ mixedDifference f k [ZMOD (2 : ℤ)^p] := by
    change (coefficientResidue p f k : ℤ) ≡ _ [ZMOD _]
    rw [coefficientResidue_cast]
    exact Int.mod_modEq _ _
  have hscaled : ((2^a * c : ℕ) : ℤ) ≡ 2^a * mixedDifference f k [ZMOD (2 : ℤ)^(a+p)] := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add] using
      (Int.ModEq.mul_left' (c := (2 : ℤ)^a) hcmod)
  have hreduce : (∃ b : ℤ, (factorialWeight k : ℤ) * b ≡
      2^a * mixedDifference f k [ZMOD (2 : ℤ)^(a+p)]) ↔
      ∃ b : ℤ, (factorialWeight k : ℤ) * b ≡ ((2^a*c : ℕ) : ℤ) [ZMOD ((2^(a+p) : ℕ) : ℤ)] := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact exists_congr fun b => ⟨fun h => h.trans hscaled.symm, fun h => h.trans hscaled⟩
  rw [hreduce, integer_congruence_iff_gcd, gcd_two_power (factorialWeight_ne_zero k)]
  change 2 ^ min ((factorialWeight k).factorization 2) (a+p) ∣ 2^a * c ↔
    c = 0 ∨ (factorialWeight k).factorization 2 ≤ a + c.factorization 2
  by_cases hc : c = 0
  · simp [hc]
  · have hn : 2^a * c ≠ 0 := mul_ne_zero (by positivity) hc
    have hv : c.factorization 2 < p := by
      by_contra! h
      have hdiv := (Nat.prime_two.pow_dvd_iff_le_factorization hc).mpr h
      exact (not_le_of_gt (coefficientResidue_lt p f k)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hdiv)
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hn, Nat.factorization_mul (by positivity) hc,
      Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two]
    omega

/-- Least exponent defect computed only from the input table. A vanishing
Newton coefficient has no cost at output precision p. -/
def terminalPrice (p : ℕ) (f : Box side → ℤ) : ℕ :=
  Finset.univ.sup fun k : Box side =>
    if coefficientResidue p f k = 0 then 0 else
      (factorialWeight k).factorization 2 - (coefficientResidue p f k).factorization 2

/-- Exact terminal-division theorem on every finite rectangular box. -/
theorem terminal_iff_price_le (p a : ℕ) (f : Box side → ℤ) :
    Terminal p a f ↔ terminalPrice p f ≤ a := by
  rw [terminal_iff_numerator, hasNumerator_iff, terminalPrice, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left]
  apply forall_congr'
  intro k
  rw [one_coefficient_iff]
  split_ifs <;> omega

/-- The value given by the mixed Newton transform is attained and every
legal one-terminal-division realization has at least this exponent. -/
theorem least_terminal_exponent (p : ℕ) (f : Box side → ℤ) :
    IsLeast {a | Terminal p a f} (terminalPrice p f) :=
  ⟨(terminal_iff_price_le _ _ _).mpr le_rfl, fun _ ha => (terminal_iff_price_le _ _ _).mp ha⟩

/-- Forward differences of one mixed binomial coordinate are a single point mass. -/
theorem mixedDifference_binomial (m k : Box side) :
    mixedDifference (fun x => ∏ i, binomial (x i) (m i)) k = if k = m then 1 else 0 := by
  classical
  simp only [mixedDifference, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ι) (j : Fin (side i)) =>
    differenceWeight (k i) j * binomial j (m i))]
  have hi (i : ι) : (∑ j : Fin (side i), differenceWeight (k i) j * binomial j (m i)) =
      if k i = m i then (1 : ℤ) else 0 := by
    rw [difference_on_interval (k i) (fun j => binomial j (m i))]
    simpa only [binomial, Fin.ext_iff] using fwdDiff_iter_choose_zero (m i).val (k i).val
  simp_rw [hi]
  by_cases he : k = m
  · simp [he]
  · have hn : ∃ i, k i ≠ m i := by
      by_contra! h
      exact he (funext h)
    obtain ⟨i, hi⟩ := hn
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem terminalPrice_congr {p : ℕ} {f g : Box side → ℤ}
    (h : ∀ x, f x ≡ g x [ZMOD (2 : ℤ)^p]) : terminalPrice p f = terminalPrice p g := by
  have hres (k : Box side) : coefficientResidue p f k = coefficientResidue p g k :=
    congrArg Int.toNat (mixedDifference_modEq h k).eq
  simp only [terminalPrice, hres]

theorem binomial_terminal_price (p : ℕ) (hp : 0 < p) (m : Box side) :
    terminalPrice p (fun x : Box side => ∏ i, binomial (x i) (m i)) = (factorialWeight m).factorization 2 := by
  classical
  have htwo : (1 : ℤ) < 2^p := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hp)
  have hc (k : Box side) : coefficientResidue p (fun x => ∏ i, binomial (x i) (m i)) k =
      if k = m then 1 else 0 := by
    rw [coefficientResidue, mixedDifference_binomial]
    split_ifs <;> simp [Int.emod_eq_of_lt (show (0:ℤ) ≤ 1 by norm_num) htwo]
  rw [terminalPrice]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro k _
    by_cases he : k = m <;> simp [hc, he]
  · apply le_trans _ (Finset.le_sup (s := Finset.univ) (b := m) (by simp))
    simp [hc]

#print axioms mixedDifference_binomial
#print axioms terminalPrice_congr
#print axioms binomial_terminal_price
#print axioms mixed_reconstruction
#print axioms factorial_dvd_polynomial_difference
#print axioms eval_fallingPolynomial
#print axioms mixedDifference_modEq
#print axioms mixedDifference_scale
#print axioms hasNumerator_iff
#print axioms terminal_iff_numerator
#print axioms terminal_iff_price_le
#print axioms least_terminal_exponent

end Paper7.FinitePrecision
