import TrackTail
import TrackCoeffStage

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeBinary Polynomial
open NativeDfsControl.Files
open scoped Polynomial BigOperators

structure SplitSlot where
  p : Nat
  a : (Coeff p)[X]
  j : Nat
  B : Nat
  cap : (TrackGenerator.rotated a).natDegree ≤ B
  inRange : j ≤ B

noncomputable def SplitSlot.raw (s : SplitSlot) : TailJob :=
  ⟨s.p,s.B-s.j,s.j+1,fun i=>s.a.coeff (i+1)⟩

theorem range_sum (s : SplitSlot) :
    (∑ i ∈ Finset.range (s.B-s.j), s.a.coeff (s.j+1+i+1)) =
      ∑ k ∈ Finset.Icc (s.j+1) s.B, s.a.coeff (k+1) := by
  apply Finset.sum_bij (fun i _=>s.j+1+i)
  · intro i hi
    exact Finset.mem_Icc.mpr ⟨by omega,by have := Finset.mem_range.mp hi; omega⟩
  · intro a ha b hb h
    omega
  · intro k hk
    have h := Finset.mem_Icc.mp hk
    refine ⟨k-(s.j+1),Finset.mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rfl

/-- The fixed next-state coefficient update appearing in division by the
monic quadratic. It reads a real contiguous coefficient tape and no result
is supplied as an auxiliary input. This is one slot, not the whole state loop. -/
theorem prints_split_slot :
    Prints (fun s : SplitSlot=>s.raw.file)
      (fun s=>encode s.p ((TrackGenerator.split s.a).coeff s.j)) := by
  apply (prints_tail_sum.reindex SplitSlot.raw).congr
  intro s
  apply congrArg (encode s.p)
  rw [TrackGenerator.bounded_split_coeff _ _ _ s.cap]
  change partialAcc (fun i=>s.a.coeff (s.j+1+i+1)) (s.B-s.j) = _
  rw [partial_sum]
  exact range_sum s

#print axioms range_sum
#print axioms prints_split_slot
end SharpETH.Compact.ActualTrack
