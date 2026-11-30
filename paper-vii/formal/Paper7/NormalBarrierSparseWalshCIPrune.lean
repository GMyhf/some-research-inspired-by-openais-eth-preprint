import Paper7.NormalBarrierSparseWalshCIRetain
import Paper7.NormalBarrierSparseWalshCIThreshold

/-! The decoder prunes only the explicitly generated candidate list. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open Finset
open scoped BigOperators Classical
variable {I : Type*} [Fintype I]

def pruned (k : ℕ) (keys : List I) (z : I→ℤ) := keep (Largest.top (fun i=>(z i).natAbs) keys k) z

theorem prune_size (k : ℕ) (keys : List I) (uniq : keys.Nodup) (z : I→ℤ) : (support (pruned k keys z)).card≤k :=
  (card_le_card (keep_support _ _)).trans (((Largest.size _ _ _ uniq).le).trans (min_le_left ..))

theorem prune_error (k : ℕ) (keys : List I) (uniq : keys.Nodup) (x z : I→ℤ)
    (represented : support z⊆keys.toFinset) (U : Finset I) (uc : U.card≤k) :
    dist x (pruned k keys z)≤2*dist x z+part Uᶜ x := by
  let T:=Largest.top (fun i=>(z i).natAbs) keys k
  let V:=U∩keys.toFinset
  have enough : V.card≤k:=(card_le_card inter_subset_left).trans uc
  have larger : part V z≤part T z:=optimal_part z keys uniq k V inter_subset_right enough
  rw [cut_comparator z U keys.toFinset represented] at larger
  have pv:=partition z U
  have pt:=partition z T
  have sparse : part Tᶜ z≤part Uᶜ z:=by omega
  have trunc := keep_loss T z
  have tri := dist_triangle x z (pruned k keys z)
  have stable := tail_stable x z U
  change dist z (pruned k keys z)=part Tᶜ z at trunc
  omega

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.prune_error
