import Paper7.NormalBarrierSingletons
import Paper7.NormalBarrierLearning
import Mathlib.Data.Finset.Interval

/-! The singleton-slice ANF lower bound used in NB2b and NB2c. Original
and auxiliary coordinates may be arbitrarily numerous. The nonzero terms
of the unrestricted ANF must project onto every monomial between the
accepting one-set and the full free-coordinate set. -/

namespace Paper7.NormalBarrier.WitnessPins

open scoped BigOperators Classical

variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem original_monomial (c : Finset V → ZMod 2) (A U B : Finset V)
    (hit : restrictCoeff c A U B ≠ 0) :
    ∃ M ∈ supportOf c, M ∩ A = B := by
  obtain ⟨M,_,enabled⟩ := Finset.exists_ne_zero_of_sum_ne_zero hit
  by_cases on : M ∩ A = B
  · refine ⟨M,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,on⟩
    simpa [on] using enabled
  · simp [on] at enabled

/-- A full Boolean subcube containing a single accepted point forces the
enumerated original monomials, not just an abstract sparsity bound. -/
theorem slice_terms (c : Finset V → ZMod 2) (A U t : Finset V)
    (singleton : ∀ B ⊆ A, anf c (B ∪ (U \ A)) = if B=t then 1 else 0) :
    Finset.Icc t A ⊆ (supportOf c).image (fun M => M ∩ A) := by
  classical
  let ex : Finset V → ZMod 2 := guarded (deltaTerms tᶜ) (deltaCoeff tᶜ)
  have ex_val (B : Finset V) : anf ex B = if B=t then 1 else 0 := by
    rw [show anf ex B = moment (deltaTerms tᶜ) (deltaCoeff (R := ZMod 2) tᶜ) Bᶜ from
      opposite_eval _ _ _,delta_eval]
    simp [eq_comm]
  have same (B : Finset V) (hB : B⊆A) : restrictCoeff c A U B = ex B := by
    apply sub_eq_zero.mp
    apply anf_faithful (fun d => restrictCoeff c A U d - ex d) B
    intro d hd
    unfold anf
    rw [Finset.sum_sub_distrib]
    change anf (restrictCoeff c A U) d - anf ex d = 0
    rw [restricted_anf _ _ _ _ (hd.trans hB),singleton _ (hd.trans hB),ex_val,sub_self]
  intro B hB
  obtain ⟨low,high⟩ := Finset.mem_Icc.mp hB
  have base : B∈deltaTerms tᶜ := by
    unfold deltaTerms
    refine Finset.mem_image.mpr ⟨B \ t,Finset.mem_powerset.mpr ?_,?_⟩
    · intro i hi
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    · rw [compl_compl,Finset.union_sdiff_of_subset low]
  have hit : restrictCoeff c A U B ≠ 0 := by
    rw [same _ high]
    change guarded _ _ _ ≠ _
    rw [guarded,if_pos base]
    exact delta_nonzero _ _
  exact Finset.mem_image.mpr (original_monomial c A U B hit)

/-- Includes the number of required nonzero terms and a genuine monomial
using every original free variable. -/
theorem slice_lower (c : Finset V → ZMod 2) (A U t : Finset V) (within : t ⊆ A)
    (singleton : ∀ B ⊆ A, anf c (B ∪ (U \ A)) = if B=t then 1 else 0) :
    2^(A.card-t.card) ≤ (supportOf c).card ∧ ∃ M ∈ supportOf c, A ⊆ M := by
  have projected := slice_terms c A U t singleton
  constructor
  · have bound := (Finset.card_le_card projected).trans Finset.card_image_le
    rwa [Finset.card_Icc_finset within] at bound
  · obtain ⟨M,mem,whose⟩ := Finset.mem_image.mp (projected (Finset.mem_Icc.mpr ⟨within,Finset.Subset.rfl⟩))
    refine ⟨M,mem,?_⟩
    intro i hi
    rw [←whose] at hi
    exact (Finset.mem_inter.mp hi).1

/-- Existential projection in the original coordinates permits arbitrary
numbers of auxiliary extensions. One true extension at the singleton
gives a full original subcube after that same auxiliary word is fixed. -/
theorem existential_lower (c : Finset V → ZMod 2) (A P H t : Finset V)
    (inA : t ⊆ A) (sep : Disjoint A H)
    (projects : ∀ B ⊆ A, (∃ Y ⊆ H, anf c ((B ∪ (P \ A)) ∪ Y) ≠ 0) ↔ B = t) :
    2^(A.card-t.card) ≤ (supportOf c).card ∧ ∃ M ∈ supportOf c, A ⊆ M := by
  obtain ⟨Y,aux,yes⟩ := (projects t inA).mpr rfl
  have outside : Disjoint A Y := sep.mono_right aux
  have pinned (B : Finset V) :
      B ∪ ((P ∪ Y) \ A) = ((B ∪ (P \ A)) ∪ Y) := by
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff]
    have dis : i∈Y → i∉A := fun hi hA => Finset.disjoint_left.mp outside hA hi
    tauto
  apply slice_lower c A (P∪Y) t inA
  intro B hB
  rw [pinned]
  by_cases e : B = t
  · subst B
    rw [if_pos rfl]
    generalize hv : (anf c ((t∪(P\A))∪Y)) = v at yes ⊢
    fin_cases v
    · exact (yes rfl).elim
    · rfl
  · rw [if_neg e]
    by_contra nz
    exact e ((projects B hB).mp ⟨Y,aux,nz⟩)

end Paper7.NormalBarrier.WitnessPins

#print axioms Paper7.NormalBarrier.WitnessPins.slice_lower
#print axioms Paper7.NormalBarrier.WitnessPins.existential_lower
