import Paper7.FinitePrecisionNewton
import PrecisionAlgebra
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Local quotient of an integer polynomial on a rectangular promise

The pointwise hypothesis concerns ordinary integer values, and does not
postulate coefficientwise divisibility. Refining the coordinate stride by
2^floor(log₂(a+1)) produces an actual integral polynomial for the quotient.
-/

namespace Paper7.FinitePrecision

open scoped BigOperators
open Finset
open PrecisionAlgebra (cutContent)

private theorem pair_products {R : Type*} [CommMonoid R] (g : ℕ → R) (k : ℕ) :
    (∏ j ∈ range (2*k), g j) =
      (∏ j ∈ range k, g (2*j)) * ∏ j ∈ range k, g (2*j+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, Finset.prod_range_succ]
    ac_rfl

/-- At an affine input with dyadic stride, each of the first s factorial
valuation levels divides the falling power as a ring element. -/
theorem truncated_content_dvd_falling {R : Type*} [CommRing R] (s n : ℕ) (y : R) :
    (2 : R) ^ cutContent s n ∣ ∏ j ∈ range n, ((2 : R)^s*y-j) := by
  induction s generalizing n with
  | zero => simp [cutContent]
  | succ s ih =>
    let k := n/2
    let g : ℕ → R := fun j => (2 : R)^(s+1)*y-j
    have evenFactors (j : ℕ) : g (2*j) = 2*((2:R)^s*y-j) := by
      simp only [g, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have evenProduct : (∏ j ∈ range k, g (2*j)) =
        (2 : R)^k * ∏ j ∈ range k, ((2:R)^s*y-j) := by
      simp only [evenFactors, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hpair : (2 : R)^(k + cutContent s k) ∣ ∏ j ∈ range (2*k), g j := by
      rw [pair_products, evenProduct, pow_add]
      exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ (ih k)) _
    change (2 : R)^(k + cutContent s k) ∣ ∏ j ∈ range n, g j
    have hor : n = 2*k ∨ n = 2*k+1 := by dsimp [k]; omega
    rcases hor with he | ho
    · rwa [he] at *
    · calc
        (2 : R)^(k + cutContent s k) ∣ ∏ j ∈ range (2*k), g j := hpair
        _ ∣ ∏ j ∈ range n, g j := by rw [ho, Finset.prod_range_succ]; exact dvd_mul_right _ _

private theorem factorial_valuation_half (n : ℕ) :
    n.factorial.factorization 2 = n/2 + (n/2).factorial.factorization 2 := by
  let k := n/2
  change n.factorial.factorization 2 = k + k.factorial.factorization 2
  have hor : n = 2*k ∨ n = 2*k+1 := by dsimp [k]; omega
  rcases hor with he | ho
  · conv_lhs => rw [he, Nat.factorization_factorial_mul Nat.prime_two]
    omega
  · have hodd : (2*k+1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    conv_lhs => rw [ho, Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
      Finsupp.add_apply, hodd, Nat.factorization_factorial_mul Nat.prime_two]
    omega

theorem factorial_content_below (s n : ℕ) (hn : n < 2^(s+1)) :
    cutContent s n = n.factorial.factorization 2 := by
  induction s generalizing n with
  | zero =>
    have h : n=0 ∨ n=1 := by norm_num at hn; omega
    rcases h with rfl | rfl <;> simp [cutContent]
  | succ s ih =>
    have hh : n/2 < 2^(s+1) := by rw [pow_succ] at hn; omega
    rw [cutContent, ih _ hh, factorial_valuation_half n]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {side : ι → ℕ}

omit [DecidableEq ι] in
private theorem enough_content (s a : ℕ) (h : a+2 ≤ 2^(s+1)) (k : Box side) :
    min a ((factorialWeight k).factorization 2) ≤ ∑ i, cutContent s (k i).val := by
  classical
  by_cases ht : ∀ i, (k i).val < 2^(s+1)
  · simp only [factorialWeight, Nat.factorization_prod_apply (fun i _ => Nat.factorial_ne_zero (k i).val)]
    simp_rw [fun i => factorial_content_below s (k i).val (ht i)]
    exact min_le_right _ _
  · obtain ⟨i, hi⟩ := not_forall.mp ht
    exact (min_le_left _ _).trans
      ((PrecisionAlgebra.large_index_covers_division s a (k i).val h (by omega)).trans
        (Finset.single_le_sum (f := fun j => cutContent s (k j).val) (fun j _ => Nat.zero_le _) (by simp)))

private theorem carry_divisor (a t d : ℕ) (b : ℤ) (hd : d ≠ 0)
    (hc : min a (d.factorization 2) ≤ t) (hb : (2 : ℤ)^a ∣ d*b) :
    (2 : ℤ)^a ∣ (2 : ℤ)^t*b := by
  by_cases hz : b = 0
  · simp [hz]
  have hn : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hnat : 2^a ∣ d*b.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hb
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hd hn)).mp hnat
  rw [Nat.factorization_mul hd hn, Finsupp.add_apply] at hv
  have hout : 2^a ∣ 2^t*b.natAbs := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by positivity) hn)).mpr
    rw [Nat.factorization_mul (by positivity) hn, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two]
    omega
  apply Int.natAbs_dvd_natAbs.mp
  simpa [Int.natAbs_mul] using hout

/-- The mixed falling-power polynomial after specializing every variable to
its scaled input. -/
noncomputable def scaledBasis (s : ℕ) (k : Box side) : MvPolynomial ι ℤ :=
  ∏ i, ∏ j ∈ range (k i).val, ((2 : MvPolynomial ι ℤ)^s * MvPolynomial.X i - (j : MvPolynomial ι ℤ))

omit [DecidableEq ι] in
private theorem scaledBasis_content (s : ℕ) (k : Box side) :
    (2 : MvPolynomial ι ℤ)^(∑ i, cutContent s (k i).val) ∣ scaledBasis s k := by
  classical
  rw [scaledBasis, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact truncated_content_dvd_falling s (k i).val (MvPolynomial.X i)

omit [DecidableEq ι] in
private theorem eval_scaledBasis {small : ι → ℕ} (s : ℕ) (k : Box side)
    (y : Box small) (x : Box side) (hxy : ∀ i, (x i).val = 2^s*(y i).val) :
    MvPolynomial.eval (fun i => ((y i).val : ℤ)) (scaledBasis s k) =
      (∏ i, binomial (x i) (k i)) * (factorialWeight k : ℤ) := by
  classical
  rw [scaledBasis, map_prod, factorialWeight, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [map_prod, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, map_natCast]
  have he : ((2 : ℤ)^s * ((y i).val : ℤ)) = ((x i).val : ℤ) := by exact_mod_cast (hxy i).symm
  rw [he, ← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  simp [binomial, mul_comm]

/-- Full rectangular divisibility of the values, at integer precision,
implies an integral quotient polynomial on every sampled dyadic subcell.
Here the containing box can already have any fixed origin. -/
theorem local_quotient_polynomial (a s : ℕ) (hs : a+2 ≤ 2^(s+1))
    (P : MvPolynomial ι ℤ) (legal : ∀ x : Box side, (2 : ℤ)^a ∣
      MvPolynomial.eval (fun i => ((x i).val : ℤ)) P) :
    ∃ Q : MvPolynomial ι ℤ, ∀ (small : ι → ℕ) (y : Box small) (x : Box side),
      (∀ i, (x i).val = 2^s*(y i).val) →
      MvPolynomial.eval (fun i => ((x i).val : ℤ)) P =
        (2 : ℤ)^a * MvPolynomial.eval (fun i => ((y i).val : ℤ)) Q := by
  classical
  let f : Box side → ℤ := fun x => MvPolynomial.eval (fun i => ((x i).val : ℤ)) P
  have df (k : Box side) : (factorialWeight k : ℤ) ∣ mixedDifference f k :=
    factorial_dvd_polynomial_difference P k
  choose b hb using df
  have hterm (k : Box side) : (2 : MvPolynomial ι ℤ)^a ∣ MvPolynomial.C (b k) * scaledBasis s k := by
    let t := ∑ i, cutContent s (k i).val
    have hd : factorialWeight k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.factorial_ne_zero _)
    have hv : (2 : ℤ)^a ∣ (factorialWeight k : ℤ) * b k := by
      rw [← hb k]
      exact Finset.dvd_sum (fun x _ => dvd_mul_of_dvd_right (legal x) _)
    obtain ⟨v, hv⟩ := carry_divisor a t _ (b k) hd (enough_content s a hs k) hv
    obtain ⟨q, hq⟩ := scaledBasis_content s k
    refine ⟨MvPolynomial.C v * q, ?_⟩
    have hm := congrArg (MvPolynomial.C : ℤ →+* MvPolynomial ι ℤ) hv
    simp only [map_mul, map_pow, map_ofNat] at hm
    rw [hq]
    change _ * ((2 : MvPolynomial ι ℤ)^t * q) = _
    linear_combination q * hm
  choose qs hqs using hterm
  refine ⟨∑ k, qs k, fun small y x hxy => ?_⟩
  change f x = _
  rw [← mixed_reconstruction f x, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hh := congrArg (MvPolynomial.eval (fun i => ((y i).val : ℤ))) (hqs k)
  rw [map_mul, MvPolynomial.eval_C, eval_scaledBasis s k y x hxy, map_mul,
    map_pow, map_ofNat] at hh
  rw [hb k, ← hh]
  ring

#print axioms truncated_content_dvd_falling
#print axioms factorial_content_below
#print axioms local_quotient_polynomial

end Paper7.FinitePrecision
