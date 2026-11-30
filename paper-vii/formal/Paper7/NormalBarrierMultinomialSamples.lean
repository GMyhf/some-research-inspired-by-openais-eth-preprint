import Paper7.NormalBarrierBalancedWitnessSampling
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.MvPolynomial.Basic

/-! Exact histogram probabilities for genuinely independent uniform
ordered samples. Coefficient comparison proves the multinomial fiber
cardinality and retains all multiplicities of repeated samples. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open Finset MvPolynomial
open scoped BigOperators Classical

variable {J : Type} [Fintype J] [DecidableEq J]

def index (m : J→ℕ) : J→₀ℕ := Finsupp.equivFunOnFinite.symm m

omit [DecidableEq J] in
theorem index_injective : Function.Injective (index (J:=J)) := Finsupp.equivFunOnFinite.symm.injective

def histogram {n : ℕ} (x : Fin n→J) : J→₀ℕ := ∑i,Finsupp.single (x i) 1

omit [Fintype J] in
theorem histogram_at {n : ℕ} (x : Fin n→J) (j : J) :
    histogram x j=(univ.filter (fun i=>x i=j)).card := by
  simp only [histogram,Finsupp.finset_sum_apply,Finsupp.single_apply,Finset.card_eq_sum_ones,Finset.sum_filter]

omit [DecidableEq J] in
theorem histogram_sum {n : ℕ} (x : Fin n→J) : (∑j,histogram x j)=n := by
  simp only [histogram,Finsupp.finset_sum_apply]
  rw [Finset.sum_comm]
  simp

theorem power_monomial (m : J→ℕ) :
    (∏j : J,(X j : MvPolynomial J ℕ)^m j)=monomial (index m) 1 := by
  simp only [X_pow_eq_monomial,←monomial_sum_one]
  apply congrArg (fun d : J→₀ℕ=>(monomial d 1 : MvPolynomial J ℕ))
  ext j
  simp [index,Finsupp.finset_sum_apply,Finsupp.single_apply]

omit [DecidableEq J] in
theorem sample_expansion (n : ℕ) :
    (∑j : J,(X j : MvPolynomial J ℕ))^n=
      ∑x : Fin n→J,monomial (histogram x) 1 := by
  calc
    _ =∏_i : Fin n,∑j : J,(X j : MvPolynomial J ℕ) := by simp
    _ =∑x : Fin n→J,∏i : Fin n,(X (x i) : MvPolynomial J ℕ) :=
      Fintype.prod_sum (fun (_ : Fin n) (j : J)=>(X j : MvPolynomial J ℕ))
    _ =_ := by
      apply sum_congr rfl
      intro x _
      simpa only [histogram,X] using (monomial_sum_one univ (fun i=>Finsupp.single (x i) 1)).symm

theorem coefficient_multinomial (n : ℕ) (m : J→ℕ) :
    coeff (index m) ((∑j : J,(X j : MvPolynomial J ℕ))^n)=
      if ∑j,m j=n then Nat.multinomial univ m else 0 := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  have term (a : J→ℕ) :
      (Nat.multinomial univ a : MvPolynomial J ℕ)*∏j,(X j : MvPolynomial J ℕ)^a j=
        monomial (index a) (Nat.multinomial univ a) := by
    rw [power_monomial]
    change C (Nat.multinomial univ a)*monomial (index a) 1=_
    rw [C_mul_monomial,mul_one]
  simp only [term,coeff_sum,coeff_monomial,index_injective.eq_iff]
  simp only [sum_ite_eq',mem_piAntidiag,mem_univ,implies_true,and_true]

theorem histogram_count (n : ℕ) (m : J→ℕ) :
    (univ.filter (fun x : Fin n→J=>histogram x=index m)).card=
      if ∑j,m j=n then Nat.multinomial univ m else 0 := by
  have h:=coefficient_multinomial n m
  rw [sample_expansion,coeff_sum] at h
  simpa only [coeff_monomial,Finset.card_eq_sum_ones,Finset.sum_filter,eq_comm] using h

theorem histogram_fiber (n : ℕ) (m : J→ℕ) (total : ∑j,m j=n) :
    Fintype.card {x : Fin n→J // histogram x=index m}=Nat.multinomial univ m := by
  simpa only [Fintype.card_subtype,if_pos total] using histogram_count n m

#print axioms histogram_count
#print axioms histogram_fiber

end Paper7.NormalBarrier.WitnessPoisson
end
