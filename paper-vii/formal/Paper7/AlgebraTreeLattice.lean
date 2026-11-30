import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! Fractional column modules in a valuation field. Finite maximization of
the multiplicative valuation chooses a pivot even when original columns
have arbitrary poles. No entire tensor coefficient table is an input to
the column routine. -/

namespace Paper7.TreeDescent

open scoped BigOperators

variable (O K : Type*) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

private def insertZero (m : ℕ) : (Fin m → K) →ₗ[O] (Fin (m+1) → K) where
  toFun z := Fin.cons 0 z
  map_add' _ _ := by funext i; cases i using Fin.cases <;> simp
  map_smul' _ _ := by funext i; cases i using Fin.cases <;> simp

/-- Eliminate one spatial coordinate at a time. At most w original-space
vectors suffice and their coordinates in the input columns are integral.
Columns and returned generators may have poles in every spatial coordinate. -/
theorem fractional_column_generators {ι : Type*} [Fintype ι] (w : ℕ)
    (v : ι → Fin w → K) :
    ∃ (g : Fin w → Fin w → K) (c : ι → Fin w → O),
      (∀ j, g j ∈ Submodule.span O (Set.range v)) ∧ ∀ i, v i = ∑ j, c i j • g j := by
  classical
  induction w with
  | zero =>
    exact ⟨Fin.elim0,fun _ => Fin.elim0,fun j => j.elim0,fun _ => Subsingleton.elim _ _⟩
  | succ w ih =>
    rcases isEmpty_or_nonempty ι with hem | hne
    · exact ⟨0,0,fun _ => Submodule.zero_mem _,fun i => isEmptyElim i⟩
    let ν := ValuationRing.valuation O K
    obtain ⟨p,_,hp⟩ := Finset.univ.exists_max_image (fun i => ν (v i 0)) Finset.univ_nonempty
    have hr (i : ι) : ∃ r : O, r • v p 0 = v i 0 := hp i (Finset.mem_univ _)
    choose a ha using hr
    let S := Submodule.span O (Set.range v)
    have hmem (i : ι) : v i ∈ S := Submodule.subset_span (Set.mem_range_self _)
    let z (i : ι) := v i - a i • v p
    let t (i : ι) (j : Fin w) := z i j.succ
    let ins := insertZero O K w
    have hins (i : ι) : ins (t i) = z i := by
      funext j
      cases j using Fin.cases with
      | zero => exact (sub_eq_zero.mpr (ha i).symm).symm
      | succ j => rfl
    obtain ⟨b,c,hb,hc⟩ := ih t
    have him : Submodule.span O (Set.range t) ≤ S.comap ins := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ins (t i) ∈ S
      rw [hins]
      exact S.sub_mem (hmem i) (S.smul_mem _ (hmem p))
    refine ⟨Fin.cons (v p) (fun j => ins (b j)), fun i => Fin.cons (a i) (c i),
      Fin.cases (hmem p) (fun j => him (hb j)), ?_⟩
    intro i
    have htail := congrArg ins (hc i)
    rw [hins, map_sum] at htail
    simp only [map_smul] at htail
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [← htail]
    exact (add_sub_cancel _ _).symm

#print axioms fractional_column_generators

end Paper7.TreeDescent
