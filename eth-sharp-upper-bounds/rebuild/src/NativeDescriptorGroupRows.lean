import NativeBucket

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeBucket (Job)
open NativeBalancedBlock
open NativeIncidenceEnvelope

def groupRaw (a : Job) := pair (pair (tally a.J) (tally a.g)) a.q.input

theorem group_row_bounds : Computes groupRaw
    (fun a=>pair (tally a.rowsBlock.lo) (tally a.rowsBlock.hi)) := by
  let raw := copy groupRaw
  have m := raw.second.computes.then_
    (NativeIncidenceEnvelope.computes_row_tally.reindex Job.q)
  exact (m.both raw.first.computes).then_
    (measured_ends.reindex Job.rowsBlock)

theorem group_row_count : Computes groupRaw (fun a=>tally a.rowsBlock.set.card) := by
  let B := fun a : Job=>pair (tally a.rowsBlock.lo) (tally a.rowsBlock.hi)
  let b := copy B
  let p := b.second.both b.first
  apply (group_row_bounds.then_ (p.then_
      (difference (fun a : Job=>tally a.rowsBlock.hi) (fun a=>tally a.rowsBlock.lo))).computes).congr
  intro a
  simp [tally, block_size]

def relativeRow (a : Job) (j : Fin a.rowsBlock.set.card) : Fin a.q.rows.length :=
  ⟨a.rowsBlock.lo+j.val,by
    have e := (NativeBalancedBlock.endpoints a.rowsBlock).2
    have l := (NativeBalancedBlock.endpoints a.rowsBlock).1
    have hj : j.val < a.rowsBlock.hi-a.rowsBlock.lo := by
      calc j.val < a.rowsBlock.set.card := j.isLt
        _ = _ := block_size _
    change a.rowsBlock.hi≤a.q.rows.length at e
    omega⟩

theorem relative_inside (a : Job) (j : Fin a.rowsBlock.set.card) :
    relativeRow a j∈a.rowsBlock.set := by
  have l := (NativeBalancedBlock.endpoints a.rowsBlock).1
  have hj : j.val < a.rowsBlock.hi-a.rowsBlock.lo := by
    calc j.val < a.rowsBlock.set.card := j.isLt
      _ = _ := block_size _
  simp only [Block.set,Finset.mem_filter,Finset.mem_univ,true_and,relativeRow]
  omega

#print axioms group_row_bounds
#print axioms group_row_count
#print axioms relative_inside

end SharpETH.Compact.NativeDescriptorMonomials

