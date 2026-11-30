import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi

/-! First-order regular ports and the exact initial form of a marked sum.
These are identities of actual formal power series, including the empty
owner set and zero coefficients. -/

namespace Paper7.RegularPortSeries

open scoped BigOperators
open PowerSeries

variable {R J : Type*} [CommRing R] [Fintype J]

theorem product_initial (f : J → PowerSeries R) (hf : ∀ j, coeff 0 (f j)=0) :
    ((X : PowerSeries R)^Fintype.card J ∣ ∏ j, f j) ∧
      coeff (Fintype.card J) (∏ j, f j)=∏ j, coeff 1 (f j) := by
  classical
  have hd (j : J) : (X : PowerSeries R) ∣ f j :=
    X_dvd_iff.mpr (by simpa only [← coeff_zero_eq_constantCoeff_apply] using hf j)
  choose g hg using hd
  have he : (∏ j, f j)=(X : PowerSeries R)^Fintype.card J*∏ j, g j := by
    simp_rw [hg]
    rw [Finset.prod_mul_distrib]
    simp
  rw [he]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [coeff_X_pow_mul']
  simp only [le_refl,if_true,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [hg j]
  simpa only [coeff_zero_eq_constantCoeff_apply] using (coeff_succ_X_mul 0 (g j)).symm

variable [DecidableEq J]

noncomputable def marked (c : (J → Bool) → R) (port : J → Bool → PowerSeries R) : PowerSeries R :=
  ∑ z : J → Bool, C (c z)*∏ j, port j (z j)

theorem marked_initial (c : (J → Bool) → R) (port : J → Bool → PowerSeries R)
    (hzero : ∀ j b, coeff 0 (port j b)=0) (U : J → Bool → R)
    (hlinear : ∀ j b, coeff 1 (port j b)=U j b) :
    (∀ k<Fintype.card J, coeff k (marked c port)=0) ∧
      coeff (Fintype.card J) (marked c port)=∑ z, c z*∏ j, U j (z j) := by
  constructor
  · intro k hk
    simp only [marked,map_sum,coeff_C_mul]
    apply Finset.sum_eq_zero
    intro z _
    rw [X_pow_dvd_iff.mp (product_initial (fun j => port j (z j))
      (fun j => hzero j (z j))).1 k hk,mul_zero]
  · simp only [marked,map_sum,coeff_C_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [(product_initial (fun j => port j (z j)) (fun j => hzero j (z j))).2]
    simp_rw [hlinear]

theorem inverse_linear (f : PowerSeries R) (u : Rˣ)
    (hu : constantCoeff f=u) :
    coeff 0 (invOfUnit f u)=↑u⁻¹ ∧
      coeff 1 (invOfUnit f u)=-(↑u⁻¹ * ↑u⁻¹ * coeff 1 f) := by
  constructor
  · simp
  · have he := congrArg (coeff 1) (invOfUnit_mul f u hu)
    rw [coeff_one_mul,constantCoeff_invOfUnit,hu] at he
    simp only [coeff_one,one_ne_zero,if_false] at he
    have hz : coeff 1 (invOfUnit f u)*↑u=-(↑u⁻¹*coeff 1 f) := by
      linear_combination he
    have ht := congrArg (fun x : R => x*↑u⁻¹) hz
    dsimp only at ht
    rw [mul_assoc,Units.mul_inv,mul_one] at ht
    calc
      _=-(↑u⁻¹*coeff 1 f)*↑u⁻¹ := ht
      _=_ := by ring

#print axioms product_initial
#print axioms marked_initial
#print axioms inverse_linear

end Paper7.RegularPortSeries
