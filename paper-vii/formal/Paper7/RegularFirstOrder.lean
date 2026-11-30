import Paper7.RegularTraceCircuit
import Mathlib.Data.Finsupp.Weight

/-! Exact first-order tests for regular rational ports. The test on basis
vectors is sufficient in every characteristic because the tested component
is proved linear before the evaluations are used. -/

namespace Paper7.RegularFirstOrder

open scoped BigOperators
open MvPolynomial RationalCircuit RegularTraceCircuit

variable {I : Type} {F : Type*} [Field F]

theorem series_coefficient (P : MvPolynomial I F) (d : ℕ) :
    PowerSeries.coeff d (series P)=homogeneousComponent d P := by
  change PowerSeries.coeff d (DegreeComponent.scale P : PowerSeries (MvPolynomial I F))=_
  rw [Polynomial.coeff_coe,DegreeComponent.scale_coefficient]

theorem germ_constant (t : Trace I F) (h : originDen t≠0) :
    PowerSeries.coeff 0 (germ t h)=
      C (eval (fun _ => 0) t.num*(originDen t)⁻¹) := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,germ,map_mul,
    series_constant,PowerSeries.constantCoeff_invOfUnit,scalarUnit_inverse]

noncomputable def linearPart (t : Trace I F) : MvPolynomial I F :=
  C (originDen t)⁻¹*homogeneousComponent 1 t.num -
    C (eval (fun _ => 0) t.num*((originDen t)⁻¹)^2)*homogeneousComponent 1 t.den

theorem germ_linear (t : Trace I F) (h : originDen t≠0) :
    PowerSeries.coeff 1 (germ t h)=linearPart t := by
  have hu : PowerSeries.constantCoeff (series t.den)=
      (scalarUnit (I:=I) (originDen t) h : MvPolynomial I F) := series_constant t.den
  rw [germ,PowerSeries.coeff_one_mul,
    (RegularPortSeries.inverse_linear _ _ hu).2,
    PowerSeries.constantCoeff_invOfUnit,scalarUnit_inverse,
    series_constant,series_coefficient,series_coefficient]
  simp only [linearPart,map_mul,map_pow]
  ring

theorem linearPart_homogeneous (t : Trace I F) : (linearPart t).IsHomogeneous 1 :=
  ((homogeneousComponent_isHomogeneous 1 t.num).C_mul _).sub
    ((homogeneousComponent_isHomogeneous 1 t.den).C_mul _)

theorem degree_one_single (s : I →₀ ℕ) (hs : s.degree=1) :
    ∃ i, s=Finsupp.single i 1 := by
  classical
  have hn : s≠0 := by intro h; subst s; simp at hs
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi0 : s i≠0 := Finsupp.mem_support_iff.mp hi
  have hi1 : s i=1 := by have := Finsupp.le_degree i s; omega
  have hsum : ∑ j ∈ s.support.erase i, s j=0 := by
    have hh := Finset.sum_erase_add s.support (fun j => s j) hi
    change (∑ j ∈ s.support.erase i, s j)+s i=s.degree at hh
    omega
  refine ⟨i,?_⟩
  ext j
  by_cases hji : j=i
  · subst j; simpa using hi1
  · have hj0 : s j=0 := by
      by_cases hj : j∈s.support
      · exact (Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_erase.mpr ⟨hji,hj⟩)
      · exact Finsupp.notMem_support_iff.mp hj
    simp [Finsupp.single_eq_of_ne hji,hj0]

variable [Fintype I] [DecidableEq I]

theorem linear_expansion (P : MvPolynomial I F) (hP : P.IsHomogeneous 1) :
    P=∑ i, C (coeff (Finsupp.single i 1) P)*X i := by
  ext s
  by_cases hs : s.degree=1
  · obtain ⟨i,rfl⟩ := degree_one_single s hs
    simp [coeff_sum,coeff_C_mul,coeff_X',Finsupp.single_left_inj one_ne_zero]
  · have hzero := hP.coeff_eq_zero hs
    rw [hzero,coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : Finsupp.single i 1≠s := by
      intro he
      apply hs
      rw [← he]
      simp [Finsupp.degree,Finsupp.support_single_ne_zero _ one_ne_zero]
    simp [coeff_C_mul,coeff_X',hi]

def basisPoint (i : I) : I → F := fun j => if j=i then 1 else 0

theorem basis_coefficient (P : MvPolynomial I F) (hP : P.IsHomogeneous 1) (i : I) :
    eval (basisPoint i) P=coeff (Finsupp.single i 1) P := by
  conv_lhs => rw [linear_expansion P hP]
  simp [basisPoint]

theorem basis_test (P Q : MvPolynomial I F) (hP : P.IsHomogeneous 1)
    (hQ : Q.IsHomogeneous 1) :
    P=Q ↔ ∀ i, eval (basisPoint i) P=eval (basisPoint i) Q := by
  constructor
  · rintro rfl i; rfl
  · intro h
    rw [linear_expansion P hP,linear_expansion Q hQ]
    apply Finset.sum_congr rfl
    intro i _
    rw [← basis_coefficient P hP i,← basis_coefficient Q hQ i,h]

/-- An exact finite test for a chosen literal port. Unlike an arbitrary
finite-field interpolation test it uses a proved homogeneous degree-one
component and is sound over every field. -/
theorem port_test (t : Trace I F) (h : originDen t≠0) (i : I) :
    (PowerSeries.coeff 0 (germ t h)=0 ∧ PowerSeries.coeff 1 (germ t h)=X i) ↔
      eval (fun _ => 0) t.num=0 ∧
        ∀ j, eval (basisPoint j) (linearPart t)=if i=j then 1 else 0 := by
  rw [germ_constant,germ_linear]
  have hc : C (eval (fun _ => 0) t.num*(originDen t)⁻¹)=(0 : MvPolynomial I F) ↔
      eval (fun _ => 0) t.num=0 := by simp [h]
  rw [hc,basis_test _ _ (linearPart_homogeneous t) (isHomogeneous_X F i)]
  simp [basisPoint]

#print axioms germ_constant
#print axioms germ_linear
#print axioms linearPart_homogeneous
#print axioms degree_one_single
#print axioms basis_test
#print axioms port_test

end Paper7.RegularFirstOrder
