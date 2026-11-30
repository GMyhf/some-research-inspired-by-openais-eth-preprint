import Paper7.AlgebraSixFactors
import Mathlib.Algebra.Polynomial.Coeff

/-! A linear functional of a product of truncated jets across two sets of
owners has an explicit decomposition with one scalar term per retained
coefficient. A scalar factor on either side can depend jointly on every
symbol of that side. -/

namespace Paper7.JetEntrances

open Finset Polynomial
open scoped BigOperators Polynomial Classical

variable {P A M L : Type} [Fintype A] [DecidableEq A] [CommMonoid M] [CommRing L]

def member (owner : P → A) (U : Finset A) (p : P) : Bool := decide (owner p ∈ U)

def half (owner : P → A) (U : Finset A) (localValue : (a : A) → ({p : P // owner p = a} → Bool) → M)
    (side : Bool) (input : {p : P // member owner U p = side} → Bool) : M :=
  ∏ a, if live : decide (a ∈ U) = side then
    localValue a (fun p => input ⟨p.val, by unfold member; rw [p.property]; exact live⟩) else 1

theorem split (owner : P → A) (U : Finset A) (localValue : (a : A) → ({p : P // owner p = a} → Bool) → M)
    (input : P → Bool) :
    half owner U localValue true (fun p => input p.val) * half owner U localValue false (fun p => input p.val)
      = ∏ a, localValue a (fun p => input p.val) := by
  unfold half
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  by_cases h : a ∈ U <;> simp [h]

def read {J : ℕ} (weight : Fin J → L) (p : L[X]) := ∑ d, weight d * p.coeff d.val

def response {J : ℕ} (weight : Fin J → L) (p : L[X]) (i : Fin J) :=
  ∑ d : Fin J, if i ≤ d then weight d * p.coeff (d.val - i.val) else 0

theorem coefficient {J : ℕ} (d : Fin J) (p q : L[X]) :
    (p * q).coeff d.val = ∑ i : Fin J,
      if i ≤ d then p.coeff i.val * q.coeff (d.val - i.val) else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l r => p.coeff l * q.coeff r)]
  change _ = ∑ i : Fin J, if i.val ≤ d.val then p.coeff i.val * q.coeff (d.val - i.val) else 0
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ d.val then p.coeff i * q.coeff (d.val - i) else 0),
    ← sum_filter]
  have active : (range J).filter (fun i => i ≤ d.val) = range (d.val + 1) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [active]

theorem bilinear {J : ℕ} (weight : Fin J → L) (p q : L[X]) :
    read weight (p * q) = ∑ i : Fin J, p.coeff i.val * response weight q i := by
  unfold read response
  simp_rw [coefficient, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro d _
  by_cases h : i ≤ d <;> simp [h, mul_left_comm]

noncomputable def representative {J : ℕ} (a : Fin J → L) : L[X] :=
  ∑ i, monomial i.val (a i)

theorem represented {J : ℕ} (a : Fin J → L) (i : Fin J) : (representative a).coeff i.val = a i := by
  simp only [representative, finset_sum_coeff, coeff_monomial, Fin.val_inj, sum_ite_eq', mem_univ, if_true]

theorem well_defined {J : ℕ} {p p' q q' : L[X]} (hp : ∀ i : Fin J, p.coeff i.val = p'.coeff i.val)
    (hq : ∀ i : Fin J, q.coeff i.val = q'.coeff i.val) (d : Fin J) :
    (p * q).coeff d.val = (p' * q').coeff d.val := by
  rw [coefficient, coefficient]
  apply sum_congr rfl
  intro i _
  have inside : d.val - i.val < J := (Nat.sub_le _ _).trans_lt d.isLt
  rw [hp i, hq ⟨d.val - i.val, inside⟩]

theorem linear_read {J : ℕ} (f : (Fin J → L) →ₗ[L] L) (p : L[X]) :
    f (fun i => p.coeff i.val) = read (fun i => f (Pi.single i 1)) p := by
  let x (i : Fin J) := p.coeff i.val
  calc
    _ = f (∑ i : Fin J, x i • Pi.single (M := fun _ : Fin J => L) i 1) := congrArg f (pi_eq_sum_univ' x)
    _ = _ := by simp [x, read, mul_comm]

#print axioms split
#print axioms coefficient
#print axioms bilinear
#print axioms represented
#print axioms well_defined
#print axioms linear_read

end Paper7.JetEntrances
