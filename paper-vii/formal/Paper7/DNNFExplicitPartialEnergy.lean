import Paper7.DNNFExplicitEnergy

namespace Paper7.DNNF.Explicit
open scoped BigOperators
open Complex
variable {V : Type} [Fintype V] [DecidableEq V]

theorem partial_children_mass (S : Finset V) (f : V→ℂ) (child : V→Bool→V)
    (injective : Set.InjOn (fun p : V×Bool=>child p.1 p.2)
      (↑(S.product (Finset.univ : Finset Bool)) : Set (V×Bool))) :
    (∑v∈S,(normSq (f (child v false))+normSq (f (child v true))))≤∑v,normSq (f v) := by
  let D:=S.product (Finset.univ : Finset Bool)
  let image:=D.image (fun p=>child p.1 p.2)
  have changeSum:(∑v∈S,(normSq (f (child v false))+normSq (f (child v true))))=
      ∑v∈image,normSq (f v) := by
    rw [Finset.sum_image (fun _ ha _ hb h=>injective ha hb h)]
    simp [Finset.sum_product,add_comm]
  rw [changeSum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun v _ _=>normSq_nonneg (f v))

theorem partial_support_gap (S : Finset V) (f : V→ℂ) (child : V→Bool→V)
    (injective : Set.InjOn (fun p : V×Bool=>child p.1 p.2)
      (↑(S.product (Finset.univ : Finset Bool)) : Set (V×Bool))) :
    3*mass S f≤6*branchEnergy S f child+2*∑v,normSq (f v) := by
  have each (v : V) : 6*normSq (f v)≤
      12*(normSq (f v-f (child v false))+normSq (f v-f (child v true)))+
        4*(normSq (f (child v false))+normSq (f (child v true))) := by
    have left:=normSq_compare (f v) (f (child v false))
    have right:=normSq_compare (f v) (f (child v true))
    linarith
  have sum:=Finset.sum_le_sum (s:=S) (fun v _=>each v)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  have childBound:=partial_children_mass S f child injective
  unfold mass branchEnergy at *
  rw [Finset.sum_add_distrib] at childBound ⊢
  linarith

#print axioms partial_support_gap
end Paper7.DNNF.Explicit
