import Paper7.GlobalWeightedBoolean
import Paper7.GlobalWeightedResidue

/-! Exact valuation knapsack degree bound for a signed, weighted query.
All coefficients are constructed from the actual integer weights and the
same requested bit. No polynomial representation is assumed for the query.
-/
namespace Paper7.GlobalWeighted
open scoped BigOperators Classical
open BooleanSection Polynomial

variable {A I : Type*}

def active (s : Finset A) (w : A → ℤ) := s.filter (fun a => w a ≠ 0)

theorem active_sum (s : Finset A) (c : ℤ) (w : A → ℤ) (b : A → Bool) :
    integerSum (active s w) c w b = integerSum s c w b := by
  unfold integerSum active
  rw [Finset.sum_filter]
  apply congrArg (c+·)
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : w a = 0 <;> simp [h]

noncomputable def knapsack (s : Finset A) (w : A → ℤ) (t : A → ℕ) (j : ℕ) : ℕ :=
  ((active s w).powerset.filter (fun U => (∑ a ∈ U, weightPrice (w a)) ≤ 2^j)).sup
    (fun U => ∑ a ∈ U, t a)

noncomputable def coefficient (j : ℕ) (c : ℤ) (w : A → ℤ) (U : Finset A) : F :=
  (((1+Polynomial.X : F[X])^(residue j c)) *
    ∏ a ∈ U, ((1+Polynomial.X)^(residue j (w a))-1)).coeff (2^j)

theorem coefficient_zero (j : ℕ) (c : ℤ) (w : A → ℤ) (U : Finset A)
    (h : 2^j < ∑ a ∈ U, weightPrice (w a)) : coefficient j c w U = 0 := by
  have div : (Polynomial.X : F[X])^(∑ a ∈ U, weightPrice (w a)) ∣
      ∏ a ∈ U, ((1+Polynomial.X)^(residue j (w a))-1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun a _ => price_divides_factor j (w a))
  exact Polynomial.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right div _) _ h

theorem powered_sum (j : ℕ) (s : Finset A) (c : ℤ) (w : A → ℤ) (b : A → Bool) :
    (1+Polynomial.X : F[X])^(naturalSum j s c w b) =
      (1+Polynomial.X)^(residue j c) *
        ∏ a ∈ s, (1+((1+Polynomial.X)^(residue j (w a))-1)*Polynomial.C (bitValue (b a))) := by
  unfold naturalSum
  rw [pow_add]
  apply congrArg ((1+Polynomial.X)^(residue j c)*·)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]
    apply congrArg (· * _)
    cases b a <;> simp [bitValue]

theorem coefficient_expansion (j : ℕ) (s : Finset A) (c : ℤ) (w : A → ℤ) (b : A → Bool) :
    (∑ U ∈ s.powerset, coefficient j c w U * ∏ a ∈ U, bitValue (R:=F) (b a)) =
      bitValue (R:=F) (signedBit j (integerSum s c w b)) := by
  rw [sum_bit]
  change _ = if (naturalSum j s c w b).testBit j then 1 else 0
  rw [← binary_coefficient, powered_sum, Finset.prod_one_add, Finset.mul_sum,
    Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, Polynomial.coeff_mul_C]
  rfl

noncomputable def queryPolynomial (j : ℕ) (s : Finset A) (c : ℤ)
    (w : A → ℤ) (T : A → LocalTree I) : Poly I :=
  ∑ U ∈ (active s w).powerset,
    MvPolynomial.C (coefficient j c w U) * ∏ a ∈ U, (T a).polynomial

theorem polynomial_value (j : ℕ) (s : Finset A) (c : ℤ) (w : A → ℤ)
    (T : A → LocalTree I) (x : I → Bool) :
    value (queryPolynomial j s c w T) x =
      bitValue (signedBit j (integerSum s c w (fun a => (T a).run x))) := by
  unfold queryPolynomial value
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod]
  change (∑ U ∈ (active s w).powerset,
    coefficient j c w U * ∏ a ∈ U, value (T a).polynomial x) = _
  simp_rw [LocalTree.correct]
  rw [coefficient_expansion, active_sum]

theorem polynomial_degree (j : ℕ) (s : Finset A) (c : ℤ) (w : A → ℤ)
    (T : A → LocalTree I) (t : A → ℕ) (ht : ∀ a ∈ s, (T a).depth ≤ t a) :
    (queryPolynomial j s c w T).totalDegree ≤ knapsack s w t j := by
  unfold queryPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro U hu
  by_cases h : (∑ a ∈ U, weightPrice (w a)) ≤ 2^j
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    simp only [MvPolynomial.totalDegree_C, zero_add]
    apply (MvPolynomial.totalDegree_finset_prod _ _).trans
    apply le_trans (Finset.sum_le_sum (fun a ha => (LocalTree.degree (T a)).trans
      (ht a (Finset.mem_filter.mp (Finset.mem_powerset.mp hu ha)).1)))
    exact Finset.le_sup (f := fun U => ∑ a ∈ U, t a) (Finset.mem_filter.mpr ⟨hu,h⟩)
  · rw [coefficient_zero j c w U (by omega), map_zero, zero_mul, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

theorem query_degree (j : ℕ) (s : Finset A) (c : ℤ) (w : A → ℤ)
    (T : A → LocalTree I) (t : A → ℕ) (ht : ∀ a ∈ s, (T a).depth ≤ t a) :
    Represents (fun x => signedBit j (integerSum s c w (fun a => (T a).run x)))
      (knapsack s w t j) :=
  ⟨queryPolynomial j s c w T, polynomial_degree j s c w T t ht, polynomial_value j s c w T⟩

theorem knapsack_uniform (s : Finset A) (w : A → ℤ) (t : A → ℕ) (j B : ℕ)
    (h : ∀ a ∈ s, t a ≤ B) : knapsack s w t j ≤ B*2^j := by
  apply Finset.sup_le
  intro U hu
  obtain ⟨sub, cap⟩ := Finset.mem_filter.mp hu
  have small : U.card ≤ ∑ a ∈ U, weightPrice (w a) := by
    calc
      U.card = ∑ _a ∈ U, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun a _ => weightPrice_positive (w a))
  calc
    (∑ a ∈ U, t a) ≤ ∑ _a ∈ U, B := Finset.sum_le_sum
      (fun a ha => h a (Finset.mem_filter.mp (Finset.mem_powerset.mp sub ha)).1)
    _ = B*U.card := by simp [Nat.mul_comm]
    _ ≤ B*2^j := Nat.mul_le_mul_left B (small.trans cap)

#print axioms query_degree
#print axioms knapsack_uniform
end Paper7.GlobalWeighted
