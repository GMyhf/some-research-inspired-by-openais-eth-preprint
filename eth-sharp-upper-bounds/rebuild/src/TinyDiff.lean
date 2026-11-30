import TinyCallback
import Mathlib.Data.Fintype.Powerset

/-! The physical summation over exactly 2^q binary root masks is
literally the finite-difference operator of the original proof, not
merely an abstract sum with the same number of terms. -/
noncomputable section
namespace SharpETH.Compact.TinyDiff
open Paper7 MainDifferences
open scoped BigOperators
open CircuitBlocks.Boundary.BlockEntry NativeDfsLeaf

def dropped {q : ℕ} (σ : Fin q→Bool) : Finset (Fin q) :=
  Finset.univ.filter (fun i => σ i = false)

def falseSets (q : ℕ) : (Fin q→Bool) ≃ Finset (Fin q) where
  toFun := dropped
  invFun E := fun i => decide (i ∉ E)
  left_inv σ := by
    funext i
    cases h : σ i <;> simp [dropped,h]
  right_inv E := by
    ext i
    simp [dropped]

theorem false_count {q : ℕ} (σ : Fin q→Bool) :
    (List.ofFn σ).count false = (dropped σ).card := by
  have fn : List.ofFn σ = (List.finRange q).map σ := by
    simp [List.finRange]
    rfl
  rw [fn,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  let l := (List.finRange q).filter ((· == false) ∘ σ)
  have nodup : l.Nodup := (List.nodup_finRange q).filter _
  have sig : l.toFinset = dropped σ := by
    ext i
    simp [l,dropped,Function.comp_apply]
  change l.length = _
  rw [←sig,List.toFinset_card_of_nodup nodup]

theorem kept {q : ℕ} (σ : Fin q→Bool) :
    TinyCallback.support (List.ofFn σ) = Finset.univ \ dropped σ := by
  ext i
  have h : i.val < (List.ofFn σ).length := by simpa only [List.length_ofFn] using i.isLt
  simp only [TinyCallback.support,dropped,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,
    List.getElem?_eq_getElem h,List.getElem_ofFn,Option.getD_some]
  cases σ i <;> simp

theorem actual_diff (a : TinyCallback.Job) :
    a.tiny.value a.entry = diff Finset.univ
      (fun A => trackJet a.p a.d (monomialCount a.terms A : ℤ)) := by
  let f (σ : Fin a.q→Bool) : Jet a.p (a.d+1) :=
    a.entry (List.ofFn σ) * (-1 : Jet a.p (a.d+1)) ^ ((List.ofFn σ).count false)
  let g (A : Finset (Fin a.q)) : Jet a.p (a.d+1) :=
    (-1 : Jet a.p (a.d+1))^A.card *
      trackJet a.p a.d (monomialCount a.terms (Finset.univ \ A) : ℤ)
  change (∑ b∈Finset.range (2^a.q), f (digits a.q b)) = _
  rw [← Fin.sum_univ_eq_sum_range (fun b => f (digits a.q b))]
  change (∑ b : Fin (2^a.q), f (digitOrder a.q b)) = _
  rw [(digitOrder a.q).sum_comp]
  calc
    _ = ∑ σ, g (falseSets a.q σ) := by
      apply Finset.sum_congr rfl
      intro σ _
      change f σ = g (dropped σ)
      dsimp only [f,g]
      unfold TinyCallback.Job.entry
      rw [kept,false_count,mul_comm]
    _ = _ := by
      rw [(falseSets a.q).sum_comp,diff,Finset.powerset_univ]

#print axioms falseSets
#print axioms false_count
#print axioms kept
#print axioms actual_diff
end SharpETH.Compact.TinyDiff