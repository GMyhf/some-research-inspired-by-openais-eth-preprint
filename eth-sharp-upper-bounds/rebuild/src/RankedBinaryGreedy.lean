import StreamingMinimum
import RankedBinaryLocal

namespace ETHSharpOuter.BinaryGreedyRank
open ETHSharpOuter.Greedy

private def bitFin : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val=1)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

def alphabetRank (m : ℕ) : Fin m × Bool ≃ Fin (2*m) :=
  (Equiv.prodCongr (Equiv.refl _) bitFin).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))

def trialRank (m p : ℕ) : Trial m p ≃ Fin ((2*m)^p) :=
  (Equiv.piCongrRight (fun _ : Fin p => alphabetRank m)).trans finFunctionFinEquiv

/-- Exact ordered printed slots; the rank does not merge repeated index lists. -/
def trialAt (m p : ℕ) (h : 0<(2*m)^p) (j : ℕ) : Trial m p :=
  letI : NeZero ((2*m)^p) := ⟨h.ne'⟩
  (trialRank m p).symm (Fin.ofNat _ j)

theorem trialAt_covers (m p : ℕ) (h : 0<(2*m)^p) (a : Trial m p) :
    ∃ j < (2*m)^p, trialAt m p h j = a := by
  let j := trialRank m p a
  refine ⟨j.val,j.isLt,?_⟩
  letI : NeZero ((2*m)^p) := ⟨h.ne'⟩
  simp only [trialAt]
  have he : Fin.ofNat ((2*m)^p) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [he]
  exact (trialRank m p).symm_apply_apply a

/-- The transition retains one incumbent rank/count pair and the current
candidate count; on a tie it does not replace the earlier rank.
Each recursive case calls the callback once. -/
def cachedStep (query : ℕ → ℕ) (best : ℕ×ℕ) (j : ℕ) : ℕ×ℕ :=
  let count := query j
  if best.2 ≤ count then best else (j,count)

def cachedSelect (query : ℕ → ℕ) : ℕ → ℕ → (ℕ×ℕ) → ℕ×ℕ
  | 0,_,b => b
  | k+1,j,b => cachedSelect query k (j+1) (cachedStep query b j)

theorem cached_select_refinement (query : ℕ → ℕ) (k j b : ℕ) :
    (cachedSelect query k j (b,query b)) =
      (let rank := (List.range k |>.map (j+·)).foldl (updateBest query) b
       (rank,query rank)) := by
  induction k generalizing j b with
  | zero => rfl
  | succ k ih =>
    have hr : (List.range (k+1)).map (j+·) = j :: (List.range k).map (j+1+·) := by
      rw [List.range_succ_eq_map]
      simp only [List.map_cons,List.map_map,Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro t ht
      omega
    rw [hr]
    simp only [List.foldl_cons]
    have h : cachedStep query (b,query b) j =
        (updateBest query b j,query (updateBest query b j)) := by
      by_cases q : query b ≤ query j <;> simp [cachedStep,updateBest,q]
    rw [cachedSelect,h,ih]

def selectAll (query : ℕ → ℕ) (N : ℕ) : ℕ×ℕ :=
  cachedSelect query (N-1) 1 (0,query 0)

/-- Exact min over the complete valid row range, including candidates which
do not correspond to the eventual accepted formula. -/
theorem selectAll_min (query : ℕ → ℕ) (N : ℕ) (hp : 0<N) (i : ℕ) (hi : i<N) :
    query (selectAll query N).1 ≤ query i := by
  unfold selectAll
  rw [cached_select_refinement,firstMin_streaming]
  apply firstMin_le
  apply List.mem_cons.mpr
  by_cases h : i=0
  · exact Or.inl h
  · exact Or.inr (List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by omega⟩)

#print axioms trialAt_covers
#print axioms cached_select_refinement
#print axioms selectAll_min
end ETHSharpOuter.BinaryGreedyRank

