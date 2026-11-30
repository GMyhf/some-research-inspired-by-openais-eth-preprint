import Paper7.NormalBarrierBalancedWitnessPins
import Mathlib.Algebra.Field.ZMod

/-! The quadratic mask in the half-density strengthening. Products are
actual Boolean functions in ANF; colliding unions of monomial supports
are summed in F₂. The input relation may have arbitrary auxiliary
multiplicities. -/

namespace Paper7.NormalBarrier.WitnessPins

open scoped BigOperators Classical

variable {V : Type*} [DecidableEq V] [Fintype V]

abbrev Coeff (V : Type*) := Finset V → ZMod 2

theorem eval_support (c : Coeff V) (B : Finset V) :
    (∑ s ∈ supportOf c, if s⊆B then c s else 0) = anf c B := by
  classical
  rw [← Finset.sum_filter]
  have eq : (supportOf c).filter (fun s => s⊆B) =
      B.powerset.filter (fun s => c s≠0) := by
    ext s; simp [supportOf,and_comm]
  rw [eq,Finset.sum_filter_ne_zero,anf]

def multiply (c q : Coeff V) (B : Finset V) : ZMod 2 :=
  ∑ s ∈ supportOf c, ∑ t ∈ supportOf q, if s∪t=B then c s*q t else 0

theorem multiply_eval (c q : Coeff V) (B : Finset V) :
    anf (multiply c q) B = anf c B * anf q B := by
  classical
  rw [←eval_support c B,←eval_support q B,Finset.sum_mul_sum]
  unfold anf multiply
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Finset.sum_ite_eq,Finset.mem_powerset,Finset.union_subset_iff]
  split_ifs <;> simp_all

theorem monomial_factors (c q : Coeff V) {M : Finset V} (hm : M∈supportOf (multiply c q)) :
    ∃ s ∈ supportOf c, ∃ t ∈ supportOf q, s∪t=M := by
  have nz : multiply c q M ≠ 0 := (Finset.mem_filter.mp hm).2
  obtain ⟨s,hs,non⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨t,ht,hit⟩ := Finset.exists_ne_zero_of_sum_ne_zero non
  refine ⟨s,hs,t,ht,?_⟩
  by_contra no
  simp [no] at hit

theorem multiply_size (c q : Coeff V) :
    (supportOf (multiply c q)).card ≤ (supportOf c).card*(supportOf q).card := by
  let pairs := (supportOf c) ×ˢ (supportOf q)
  have sub : supportOf (multiply c q) ⊆ pairs.image (fun st => st.1∪st.2) := by
    intro M hm
    obtain ⟨s,hs,t,ht,eq⟩ := monomial_factors c q hm
    exact Finset.mem_image.mpr ⟨(s,t),Finset.mem_product.mpr ⟨hs,ht⟩,eq⟩
  exact ((Finset.card_le_card sub).trans Finset.card_image_le).trans_eq (Finset.card_product _ _)

private theorem quadratic_size (q : Coeff V) (A : Finset V)
    (degree : ∀ t ∈ supportOf q, t⊆A ∧ t.card≤2) :
    (supportOf q).card ≤ 1+A.card+A.card.choose 2 := by
  let S := (A.powersetCard 0 ∪ A.powersetCard 1) ∪ A.powersetCard 2
  have sub : supportOf q ⊆ S := by
    intro t ht
    obtain ⟨where_,size⟩ := degree t ht
    have cases : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 := by omega
    rcases cases with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨where_,h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨where_,h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨where_,h⟩)
  have cap := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have add := Finset.card_union_le (A.powersetCard 0) (A.powersetCard 1)
  simp only [Finset.card_powersetCard,Nat.choose_zero_right,Nat.choose_one_right] at cap add
  omega

private theorem mask_value (q : Coeff V) (A P H : Finset V) (sep : Disjoint A H)
    (inside : ∀ t ∈ supportOf q, t ⊆ A) (B Y : Finset V) (aux : Y ⊆ H) :
    anf q ((B ∪ (P \ A)) ∪ Y) = anf q B := by
  rw [←eval_support,←eval_support]
  apply Finset.sum_congr rfl
  intro s hs
  have iff : s ⊆ (B ∪ (P \ A)) ∪ Y ↔ s ⊆ B := by
    constructor
    · intro all i hi
      have original := inside s hs hi
      rcases Finset.mem_union.mp (all hi) with h | y
      · exact (Finset.mem_union.mp h).resolve_right (fun t => (Finset.mem_sdiff.mp t).2 original)
      · exact (Finset.disjoint_left.mp sep original (aux y)).elim
    · exact fun all => all.trans ((Finset.subset_union_left).trans Finset.subset_union_left)
  simp only [iff]

/-- Here q is the mask 1+background on the n free variables. It is one at
the isolated address. The projected predicate need only equal the singleton
where q=1; on the remaining addresses even the projected answers are free. -/
theorem quadratic_extension_lower (c q : Coeff V) (A P H t : Finset V)
    (inA : t ⊆ A) (sep : Disjoint A H) (degree : ∀ s ∈ supportOf q, s⊆A ∧ s.card≤2)
    (atPoint : anf q t = 1)
    (projects : ∀ B ⊆ A, anf q B ≠ 0 →
      ((∃ Y ⊆ H, anf c ((B ∪ (P \ A)) ∪ Y) ≠ 0) ↔ B = t)) :
    2^(A.card-t.card) ≤ (supportOf c).card*(1+A.card+A.card.choose 2) ∧
      ∃ M ∈ supportOf c, A.card ≤ (M∩A).card+2 := by
  have projected (B : Finset V) (hB : B⊆A) :
      (∃ Y ⊆ H, anf (multiply c q) ((B ∪ (P \ A)) ∪ Y) ≠ 0) ↔ B=t := by
    constructor
    · rintro ⟨Y,hY,hit⟩
      rw [multiply_eval,mask_value q A P H sep (fun s hs => (degree s hs).1) B Y hY] at hit
      have factors := mul_ne_zero_iff.mp hit
      exact (projects B hB factors.2).mp ⟨Y,hY,factors.1⟩
    · rintro rfl
      have alive : anf q B ≠ 0 := by rw [atPoint]; decide
      obtain ⟨Y,hY,hit⟩ := (projects B hB alive).mpr rfl
      refine ⟨Y,hY,?_⟩
      rw [multiply_eval,mask_value q A P H sep (fun s hs => (degree s hs).1) B Y hY]
      exact mul_ne_zero hit alive
  obtain ⟨size,M,mem,contains⟩ := existential_lower (multiply c q) A P H t inA sep projected
  obtain ⟨s,hs,u,hu,eq⟩ := monomial_factors c q mem
  refine ⟨(size.trans (multiply_size c q)).trans
    (Nat.mul_le_mul_left _ (quadratic_size q A degree)),s,hs,?_⟩
  have part : A ⊆ (s∩A) ∪ u := by
    intro i hi
    have both := contains hi
    rw [←eq] at both
    rcases Finset.mem_union.mp both with a | b
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨a,hi⟩)
    · exact Finset.mem_union_right _ b
  exact ((Finset.card_le_card part).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left (degree u hu).2 _)

end Paper7.NormalBarrier.WitnessPins

#print axioms Paper7.NormalBarrier.WitnessPins.multiply_eval
#print axioms Paper7.NormalBarrier.WitnessPins.quadratic_extension_lower
