import Paper7.AlgebraBalancedFactors
import Paper7.FinitePrecisionSlotCoefficient
import Mathlib.Data.Finset.BooleanAlgebra

/-! Squarefree slot extraction. The antidiagonal of a one-per-slot exponent
is parametrized exactly by the subset going to the first factor. -/

namespace Paper7.BalancedFactors

open Finset MvPolynomial
open scoped BigOperators

variable {V G R : Type} [Fintype V] [DecidableEq V] [CommRing R]

noncomputable def indicator (U : Finset V) : V →₀ ℕ := by
  classical exact Finsupp.equivFunOnFinite.symm fun i => if i∈U then 1 else 0

@[simp] theorem indicator_apply (U : Finset V) (i : V) :
    indicator U i=if i∈U then 1 else 0 := by classical simp [indicator]

theorem indicator_sum (U : Finset V) : indicator U=∑v ∈ U,Finsupp.single v 1 := by
  classical
  ext i
  simp [Finsupp.finset_sum_apply,Finsupp.single_apply,eq_comm]

theorem indicator_degree (U : Finset V) : (indicator U).degree=U.card := by
  classical
  rw [Finsupp.degree_eq_sum]
  simp

private theorem indicator_inj : Function.Injective (indicator (V:=V)) := by
  classical
  intro U W h
  ext i
  have hh : (if i∈U then (1:ℕ) else 0)=(if i∈W then 1 else 0) := by
    simpa only [indicator_apply] using DFunLike.congr_fun h i
  by_cases hU : i∈U <;> by_cases hW : i∈W <;> simp_all

/-- Exact convolution at a monomial having one copy of every vertex slot. -/
theorem squarefree_product (P Q : Poly V R) :
    coeff (indicator (Finset.univ : Finset V)) (P*Q)=
      ∑ U : Finset V, coeff (indicator U) P*coeff (indicator Uᶜ) Q := by
  classical
  rw [MvPolynomial.coeff_mul]
  symm
  apply Finset.sum_bij (fun U _ => (indicator U,indicator Uᶜ))
  · intro U _
    apply Finset.mem_antidiagonal.mpr
    ext i
    by_cases h : i∈U <;> simp [h]
  · intro U _ W _ h
    exact indicator_inj (congrArg Prod.fst h)
  · intro t ht
    have eq := Finset.mem_antidiagonal.mp ht
    let U := Finset.univ.filter (fun v => t.1 v=1)
    refine ⟨U,Finset.mem_univ _,Prod.ext ?_ ?_⟩
    all_goals
      ext i
      have h := DFunLike.congr_fun eq i
      simp only [Finsupp.add_apply,indicator_apply,mem_univ,if_true] at h
      by_cases h₁ : t.1 i=1 <;> simp [U,h₁] <;> omega
  · intros; rfl

/-- The actual exponent of the selected variables for a subset of the slots. -/
noncomputable def selection (s : V ↪ G) (U : Finset V) := (indicator U).embDomain s

@[simp] theorem selection_sum (s : V ↪ G) (U : Finset V) :
    selection s U=∑v ∈ U,Finsupp.single (s v) 1 := by
  classical
  rw [selection,indicator_sum,Finsupp.embDomain_eq_mapDomain,Finsupp.mapDomain_finset_sum]
  simp only [Finsupp.mapDomain_single]

@[simp] theorem selection_degree (s : V ↪ G) (U : Finset V) : (selection s U).degree=U.card := by
  classical
  rw [selection_sum]
  induction U using Finset.induction_on with
  | empty => simp
  | @insert v U hv ih => simp [hv,ih,Nat.add_comm]

theorem selection_congr {s t : V ↪ G} (U : Finset V) (h : ∀v∈U,s v=t v) : selection s U=selection t U := by
  rw [selection_sum,selection_sum]
  exact Finset.sum_congr rfl fun v hv => congrArg (fun a : G => Finsupp.single a 1) (h v hv)

/-- Formula (1) in the vertex-slot format over an arbitrary commutative ring.
`block` identifies the vertex owning each variable, so splitting terminal labels
never silently introduces a nonlocal linear operation. -/
theorem slot_product (s : V ↪ G) (block : G → V) (hs : ∀v,block (s v)=v) (P Q : Poly G R) :
    coeff (selection s Finset.univ) (P*Q)=
      ∑ U : Finset V,coeff (selection s U) P*coeff (selection s Uᶜ) Q := by
  let f := ProductContraction.pinProject (R:=R) s block
  have he (U : Finset V) (Y : Poly G R) : coeff (indicator U) (f Y)=coeff (selection s U) Y :=
    ProductContraction.coeff_pinProject s block hs _ Y
  rw [← he, map_mul,squarefree_product]
  simp only [he]

/-- A homogeneous left polynomial excludes every subset of the wrong size. -/
theorem slot_zero {s : V ↪ G} {U : Finset V} {P : Poly G R} {k : ℕ} (hP : P.IsHomogeneous k)
    (hk : U.card≠k) : coeff (selection s U) P=0 :=
  hP.coeff_eq_zero (by simpa only [selection_degree] using hk)

#print axioms indicator_degree
#print axioms squarefree_product
#print axioms selection_congr
#print axioms slot_product
#print axioms slot_zero

end Paper7.BalancedFactors
