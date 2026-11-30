import Paper7.FinitePrecisionMultiplicity

/-! Cross-multiplied low jets of an actual homogeneous target. -/

namespace Paper7.RadixGrid

open scoped BigOperators
open MvPolynomial DegreeComponent

variable {I R : Type*} [Fintype I] [CommRing R]

omit [Fintype I] in
theorem scale_homogeneous (H : MvPolynomial I R) (d : ℕ) (hH : H.IsHomogeneous d) :
    scale H=Polynomial.monomial d H := by
  classical
  conv_lhs => rw [← H.support_sum_monomial_coeff,map_sum]
  simp_rw [scale_monomial]
  calc
    _ = ∑α∈H.support,Polynomial.C (monomial α (coeff α H))*Polynomial.X^d := by
      apply Finset.sum_congr rfl
      intro α hα
      have hd : α.degree=d := by simpa only [Finsupp.degree_eq_weight_one] using hH (mem_support_iff.mp hα)
      rw [hd]
    _ = _ := by rw [← Finset.sum_mul,← map_sum,H.support_sum_monomial_coeff,Polynomial.C_mul_X_pow_eq_monomial]

theorem cross_low_jet (U V H : MvPolynomial I R) (d s S : ℕ) (hs : s≤S) (hH : H.IsHomogeneous d)
    (low : ∀α,order α≤d+S → coeff α (U-H*V)=0) :
    homogeneousComponent (d+s) U=H*homogeneousComponent s V := by
  have hE : homogeneousComponent (d+s) (U-H*V)=0 := by
    ext α
    rw [coeff_homogeneousComponent,coeff_zero]
    split_ifs with he
    · apply low
      have ho : order α=d+s := by simpa only [order,Finsupp.degree_eq_sum] using he
      omega
    · rfl
  rw [← scale_coefficient,map_sub,map_mul,scale_homogeneous H d hH,
    Polynomial.coeff_sub,sub_eq_zero] at hE
  rw [← scale_coefficient,← scale_coefficient]
  simpa only [Nat.add_comm d s,Polynomial.coeff_monomial_mul] using hE

#print axioms cross_low_jet
end Paper7.RadixGrid
