import Paper7.NormalBarrierPoissonAffine
import Paper7.NormalBarrierBalancedWitnessThickness

/-! NB2b by the printed fixed-size Poisson-conditioning argument,
including one original list, its actual DNF, all affine reparameterizations,
and all original-coordinate-preserving existential auxiliary relations. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open WitnessSampling WitnessThickness
open scoped BigOperators Classical

theorem nb2b (w : ℕ) (large : 256≤w) :
    let n:=w-prefixLength w
    ∃W : Finset (Finset (Fin w)),W.Nonempty ∧ W.card≤2*w^3 ∧
      (circuit W).length≤2*w^3*(4*w+4)+1 ∧
      (∀x,(circuit W).eval (setWord w x)=true ↔ x∈W) ∧
      ∀(e : Affine w) (a : ℕ) (c : WitnessPins.Coeff (Fin w ⊕ Fin a)),
        (∀z,(∃y : Finset (Fin a),anf c (z.disjSum y)≠0) ↔ (relabel e).symm z∈W) →
        2^((n+1)/2)≤(supportOf c).card ∧ ∃M∈supportOf c,n≤M.toLeft.card := by
  let A:=suffix w (schedule w large).1
  obtain ⟨W,ne,size,all⟩:=affine_list w large
  refine ⟨W,ne,size,(list_cost W).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) _),list_eval W,?_⟩
  intro e a c cp
  obtain ⟨j,hj,s,hs,zeros,one⟩:=all e
  obtain ⟨bound,M,hm,inc⟩:=plain_chart A j s hj hs zeros c
    (fun k hk=>(cp (j∪k)).trans (one k hk))
  have cards : A.card=w-prefixLength w := (suffix_counts w (schedule w large).1).2
  exact ⟨cards ▸ bound,M,hm,cards ▸ Finset.card_le_card inc⟩

#print axioms nb2b

end Paper7.NormalBarrier.WitnessPoisson
end
