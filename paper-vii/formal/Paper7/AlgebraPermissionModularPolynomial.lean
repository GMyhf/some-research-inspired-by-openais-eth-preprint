import Paper7.CapacityPatterns
import Mathlib.Algebra.Polynomial.Div

/-! An integer polynomial for a sum of local word products. On the sender
side only binomials of local residues occur; coefficients of total order
above the receiver's truncated functional vanish before reduction. -/

namespace Paper7.PermissionModularPolynomial

open Finset Polynomial
open scoped BigOperators Polynomial Classical

variable {s q : ℕ}

def order (a : Fin s → Fin q) : ℕ := ∑ i, (a i).val

def choices (s q D : ℕ) := (univ : Finset (Fin s → Fin q)).filter (fun a => order a ≤ D)

noncomputable def exponent (a : Fin s → Fin q) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

theorem cardinal (s q D : ℕ) : (choices s q D).card ≤ (s+D).choose D := by
  let put (a : choices s q D) : CapacityPatterns.BoundedExponents (Fin s) D := ⟨exponent a.val, by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (mem_filter.mp a.property).2⟩
  have inj : Function.Injective (fun a => CapacityPatterns.padExponents (put a)) := by
    intro a b e
    have E := congrArg Subtype.val (CapacityPatterns.padExponents_injective e)
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact DFunLike.congr_fun E i
  simpa [Sym.card_sym_eq_choose] using Fintype.card_le_of_injective _ inj

noncomputable def stepPoly (b : ℕ) : ℤ[X] := (1+X)^b-1

theorem divides (b : ℕ) : X ∣ stepPoly b := by
  rw [X_dvd_iff]
  simp [stepPoly,coeff_one_add_X_pow]

def row (a α : Fin s → Fin q) : ℤ := ∏ i, ((a i).val.choose (α i).val : ℤ)

noncomputable def response (b α : Fin s → Fin q) : ℤ[X] := ∏ i, (stepPoly (b i).val)^(α i).val

theorem order_dvd (b α : Fin s → Fin q) : X^(order α) ∣ response b α := by
  rw [order,← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow_of_dvd (divides (b i).val) _)

theorem one (a b : Fin q) : (1+X:ℤ[X])^(a.val*b.val) =
    ∑ r : Fin q, C ((a.val.choose r.val : ℕ) : ℤ) * (stepPoly b.val)^r.val := by
  rw [Nat.mul_comm, pow_mul]
  have e : (1+X:ℤ[X])^b.val = stepPoly b.val + 1 := by simp [stepPoly]
  rw [e,add_pow,Fin.sum_univ_eq_sum_range (fun j => C ((a.val.choose j : ℕ) : ℤ) * (stepPoly b.val)^j)]
  have sub : range (a.val+1) ⊆ range q := range_subset_range.mpr a.isLt
  rw [← sum_subset sub (f := fun r => C ((a.val.choose r : ℕ) : ℤ) * (stepPoly b.val)^r) (by
    intro r _ hr
    simp [Nat.choose_eq_zero_of_lt (by simpa using hr)])]
  apply sum_congr rfl
  intro r _
  simp [mul_comm]

theorem generated (a b : Fin s → Fin q) :
    (1+X:ℤ[X])^(∑ i, (a i).val*(b i).val) =
      ∑ α : Fin s → Fin q, C (row a α) * response b α := by
  rw [← prod_pow_eq_pow_sum]
  simp_rw [one]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro α _
  simp [row,response,map_prod,Finset.prod_mul_distrib]

def function (D : ℕ) (c : ℕ → ℤ) (P : ℤ[X]) : ℤ :=
  ∑ r ∈ range (D+1), c r * P.coeff r

theorem linear_sum {I : Type} [Fintype I] (D : ℕ) (c : ℕ→ℤ) (a : I→ℤ) (b : I→ℤ[X]) :
    function D c (∑ i, C (a i)*b i) = ∑ i, a i * function D c (b i) := by
  simp only [function,finset_sum_coeff,coeff_C_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro r _
  ring

theorem truncation (D : ℕ) (c : ℕ → ℤ) (a b : Fin s → Fin q) :
    function D c ((1+X:ℤ[X])^(∑ i, (a i).val*(b i).val)) =
      ∑ α : choices s q D, row a α.val * function D c (response b α.val) := by
  rw [generated,linear_sum,sum_coe_sort (choices s q D) (fun α => row a α * function D c (response b α))]
  symm
  apply sum_subset (filter_subset _ _)
  intro α _ out
  have high : D < order α := by simpa [choices] using out
  have zero : function D c (response b α) = 0 := by
    apply sum_eq_zero
    intro r hr
    have hr' : r ≤ D := Nat.le_of_lt_succ (mem_range.mp hr)
    rw [X_pow_dvd_iff.mp (order_dvd b α) r (hr'.trans_lt high),mul_zero]
  rw [zero,mul_zero]

#print axioms cardinal
#print axioms generated
#print axioms truncation

end Paper7.PermissionModularPolynomial
