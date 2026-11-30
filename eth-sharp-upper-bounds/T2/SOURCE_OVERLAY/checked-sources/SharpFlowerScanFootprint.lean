import SharpFlowerStepPolynomial
import SharpFlowerFullScan

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.PhysicalGreedy (best_rank_fit best_count_fit)

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

def ScanInput.bound {k : ℕ} (x : ScanInput k) : ℕ :=
  64*(x.body.length+x.limit+k+(k+1)*(k+1)+10)

theorem ScanInput.rank_bound {k : ℕ} (x : ScanInput k) {j : ℕ} (h : j≤x.limit) :
    (x.incumbent j).1≤x.limit :=
  (best_rank_fit x.cost ((k+1)*(k+1)) j).le.trans (max_le (Nat.succ_le_of_lt x.limit_pos) h)

theorem ScanInput.target_bound {k : ℕ} (x : ScanInput k) {j : ℕ} (h : j≤x.limit) :
    j/x.cap≤k+1 := by
  have z : j<(k+2)*x.cap := by
    have e : (k+2)*x.cap=(k+1)*x.cap+x.cap := Nat.succ_mul _ _
    change j≤(k+1)*x.cap at h
    have positive := x.cap_pos
    omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul x.cap_pos).mpr z)

theorem ScanInput.state_bound {k : ℕ} (x : ScanInput k) {j : ℕ} (h : j≤x.limit) :
    (x.state j).length≤x.bound := by
  have width := x.target_bound h
  have rank := x.rank_bound h
  have best : (x.incumbent j).2≤(k+1)*(k+1) := best_count_fit x.cost ((k+1)*(k+1)) j
  have m := Nat.mod_lt j x.cap_pos
  have cap : x.cap≤x.limit := by
    unfold limit
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right x.cap (show 1≤k+1 by omega)
  simp only [state,coord,winner,Position.input,pair_length,tally,List.length_replicate,bound]
  omega

theorem ScanInput.footprint_bound {k : ℕ} (x : ScanInput k) (j : ℕ) (hj : j<x.limit) :
    (x.makeStep j hj).footprint≤8*x.bound := by
  let a := x.makeStep j hj
  let B := x.bound
  have state₀ : (false::a.state).length≤B+1 := by
    rw [(x.step_eq j hj).1,List.length_cons]
    exact Nat.add_le_add_right (x.state_bound hj.le) _
  have rank := x.rank_bound hj.le
  have best : (x.incumbent j).2≤(k+1)*(k+1) := best_count_fit x.cost ((k+1)*(k+1)) j
  have width := x.target_bound hj.le
  have cap : x.cap≤x.limit := by
    unfold limit
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right x.cap (show 1≤k+1 by omega)
  have md := Nat.mod_lt j x.cap_pos
  have req : a.r.input.length≤2*B := by
    have l : x.body.length=2*x.n+2*x.M+2*x.w+(records x.rows).length+3 := by
      simp only [body,pair_length,tally,List.length_replicate,size]
      omega
    simp only [a,makeStep,RankedMask.input,RankedMask.request,query,HeartRequest.input,
      pair_length,tally,List.length_replicate,size]
    change _≤2*x.bound
    unfold bound
    omega
  have entry : a.r.entry.2.input.length≤2*B := by
    have l : x.body.length=2*x.n+2*x.M+2*x.w+(records x.rows).length+3 := by
      simp only [body,pair_length,tally,List.length_replicate,size]
      omega
    simp only [a,makeStep,Entry.input,Candidate.input,query,pair_length,packed_length,
      tally,List.length_replicate]
    have len := records_len x.rows
    change _≤2*x.bound
    unfold bound
    omega
  have result : (mixedResult k a.r.entry).length≤2*B := by
    unfold mixedResult
    unfold Entry.result
    split
    · have small : a.r.entry.2.score k≤(k+1)*(k+1)+k := by
        unfold Entry.score
        split
        · have w : a.r.entry.2.cand.q.target≤k+1 := width
          exact Nat.add_le_add (Nat.mul_le_mul_right _ w) (Nat.sub_le _ _)
        · omega
      have rankLen : a.r.entry.2.rank.length=j := List.length_replicate ..
      rw [pair_length,rankLen]
      simp only [tally,List.length_replicate]
      unfold B bound
      omega
    · have oldLen : a.r.entry.2.bestRank.length=(x.incumbent j).1 := List.length_replicate ..
      have oldCost : a.r.entry.2.bestCost=(x.incumbent j).2 := rfl
      rw [pair_length,oldLen,oldCost]
      simp only [tally,List.length_replicate]
      unfold B bound
      omega
  change (false::a.state).length+(mixedResult k a.r.entry).length+
    a.r.input.length+a.r.entry.2.input.length+2≤8*B
  have b0 : 3≤B := by unfold B bound;omega
  omega

#print axioms ScanInput.state_bound
#print axioms ScanInput.footprint_bound
end ETHSharpOuter.SparseDfs.Flower



