import Paper7.NativeDfsBudgetWalk

/-! Total prefix inspections, including infeasible next digits, are at
most a polynomial multiple of the actual number of legal addresses. -/
namespace Paper7.NativeDfsBudget
open scoped BigOperators

theorem summed (n:ℕ) (f:ℕ→ℕ):((List.range n).map f).sum=∑i∈Finset.range n,f i:=by
  induction n with
  | zero=>simp
  | succ n ih=>simp only [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,Finset.sum_range_succ,ih]

def traffic : List ℕ→ℕ→ℕ→ℕ
  | [],_,_=>1
  | w::ws,p,m=>m+2+∑i∈Finset.range (m+1),if w*i≤p then traffic ws (p-w*i) (m-i) else 0

theorem amount (w:ℕ) (ws:List ℕ) (p m:ℕ):
    (entries (w::ws) p m).length=∑i∈Finset.range (m+1),if w*i≤p then (entries ws (p-w*i) (m-i)).length else 0:=by
  rw [entries,List.length_flatMap,summed]
  apply Finset.sum_congr rfl;intro i _;split <;>simp

theorem measured (ws:List ℕ) (p m:ℕ):
    traffic ws p m≤(ws.length+1)*(m+2)*(entries ws p m).length:=by
  induction ws generalizing p m with
  | nil=>simp [traffic,entries]
  | cons w ws ih=>
    let N:=(entries (w::ws) p m).length
    have leaf_:1≤N:=zero_possible (w::ws) p m
    have total:(∑i∈Finset.range (m+1),if w*i≤p then traffic ws (p-w*i) (m-i) else 0)≤
        (ws.length+1)*(m+2)*N:=by
      dsimp only [N];rw [amount,Finset.mul_sum]
      apply Finset.sum_le_sum;intro i _
      by_cases fit:w*i≤p
      · simp only [if_pos fit];apply (ih (p-w*i) (m-i)).trans
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      · simp only [if_neg fit,Nat.mul_zero,le_refl]
    have unit:=Nat.mul_le_mul_left (m+2) leaf_
    change m+2+_≤(ws.length+1+1)*(m+2)*N
    nlinarith only [total,unit]

end Paper7.NativeDfsBudget
#print axioms Paper7.NativeDfsBudget.measured
