import Paper7.HomogeneousCompilation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Exact reconstruction of extension-valued polynomials from basis
coordinates, including the coefficient identity used to read off a
homogeneous base-field target. -/

namespace Paper7.RadixGrid

open MvPolynomial
open scoped BigOperators

variable {V : Type} {F E : Type*} [Field F] [Field E] [Algebra F E] {e : ℕ}
variable (b : Module.Basis (Fin e) F E)

noncomputable def reconstruct (x : Fin e→MvPolynomial V F) : MvPolynomial V E :=
  ∑ j,MvPolynomial.map (algebraMap F E) (x j)*C (b j)

theorem reconstruct_constants (c : E) :
    reconstruct b (fun j=> (C (b.repr c j) : MvPolynomial V F))=C c := by
  simp only [reconstruct,map_C,←map_mul,←map_sum]
  congr 1
  simpa only [Algebra.smul_def] using b.sum_repr c

theorem reconstruct_add (x y : Fin e→MvPolynomial V F) :
    reconstruct b (fun j=>x j+y j)=reconstruct b x+reconstruct b y := by
  simp [reconstruct,add_mul,Finset.sum_add_distrib]

theorem reconstruct_sum {J : Type} [Fintype J] (x : J→Fin e→MvPolynomial V F) :
    reconstruct b (fun j=>∑ i,x i j)=∑ i,reconstruct b (x i) := by
  simp only [reconstruct,map_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem reconstruct_smul (r : MvPolynomial V F) (x : Fin e→MvPolynomial V F) :
    reconstruct b (fun j=>r*x j)=MvPolynomial.map (algebraMap F E) r*reconstruct b x := by
  simp [reconstruct,Finset.mul_sum,mul_assoc]

theorem reconstruct_mul (x y : Fin e→MvPolynomial V F) :
    reconstruct b (fun t=>∑ i,∑ j,x i*y j*C (b.repr (b i*b j) t))=
      reconstruct b x*reconstruct b y := by
  rw [reconstruct_sum]
  simp_rw [reconstruct_sum,reconstruct_smul,reconstruct_constants]
  simp only [reconstruct,Finset.sum_mul,Finset.mul_sum,map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem reconstruct_coeff (x : Fin e→MvPolynomial V F) (α : V→₀ℕ) (j : Fin e) :
    b.repr ((reconstruct b x).coeff α) j=(x j).coeff α := by
  classical
  simp only [reconstruct,coeff_sum,mul_comm _ (C _),coeff_C_mul,coeff_map,mul_comm (b _) _]
  change b.repr (∑ i, (algebraMap F E) (coeff α (x i)) * b i) j = _
  simp only [← Algebra.smul_def,map_sum,map_smul,b.repr_self,
    Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
  simp

theorem one_basis [FiniteDimensional F E] :
    ∃ b : Module.Basis (Fin (Module.finrank F E)) F E, ∃ j,b j=1 := by
  classical
  have h : LinearIndepOn F (id : E→E) {1} := (linearIndepOn_singleton_iff F).mpr one_ne_zero
  let β := Module.Basis.extend h
  letI := FiniteDimensional.fintypeBasisIndex β
  let w : h.extend (Set.subset_univ {1}) := ⟨1,h.subset_extend _ (Set.mem_singleton 1)⟩
  let eqv := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis β).symm
  refine ⟨β.reindex eqv,eqv w,?_⟩
  simp [β,Module.Basis.coe_reindex,w]

theorem reconstruct_raw (j : Fin e) (hj : b j=1) (x : MvPolynomial V F) :
    reconstruct b (fun t=>if t=j then x else 0)=MvPolynomial.map (algebraMap F E) x := by
  classical
  simp [reconstruct,apply_ite,hj]

theorem component_coordinate (j : Fin e) (hj : b j=1) (x : Fin e→MvPolynomial V F)
    (d : ℕ) (H : MvPolynomial V F)
    (h : homogeneousComponent d (reconstruct b x)=MvPolynomial.map (algebraMap F E) H) :
    homogeneousComponent d (x j)=H := by
  classical
  ext α
  have hc := congrArg (coeff α) h
  rw [coeff_homogeneousComponent,coeff_map] at hc
  rw [coeff_homogeneousComponent]
  split_ifs at hc ⊢ with hd
  · rw [←reconstruct_coeff b x α j,hc,show algebraMap F E (coeff α H)=coeff α H • b j by
      rw [hj,Algebra.smul_def,mul_one]]
    simp
  · exact (algebraMap F E).injective (by simpa using hc)

#print axioms reconstruct_mul
#print axioms reconstruct_coeff
#print axioms one_basis
#print axioms component_coordinate

end Paper7.RadixGrid
