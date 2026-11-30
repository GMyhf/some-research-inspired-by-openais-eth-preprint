import NativeBucket

namespace SharpETH.Compact.NativeBucket
open NativeHighTerm (mask)

theorem cell_membership (a : Job) (i : Fin a.q.rows.length) (v : Fin a.q.n) :
    v∈a.cells[i.val]'(by rw [cells_length];exact i.isLt) ↔
      i∈a.rowsBlock.set ∧ v∈a.varsBlock.set ∧ ∃ t∈a.q.rows[i.val]'i.isLt,v∈t := by
  have hf : i.val<a.flags.length := by simp [Job.flags,mask,Job.rowsBlock,i.isLt]
  have flag : a.flags[i.val]'hf = decide (i∈a.rowsBlock.set) := by simp [Job.flags,mask]
  have same :
      a.cells[i.val]'(by rw [cells_length];exact i.isLt) =
        cell a.varsBlock (a.flags[i.val]'hf) (a.q.rows[i.val]'i.isLt) := by
    unfold Job.cells
    rw [List.getElem_zipWith]
    rfl
  rw [same,flag]
  by_cases x:i∈a.rowsBlock.set <;> by_cases y:v∈a.varsBlock.set <;>
    simp [cell,x,y,NativeBalancedBlock.Site.selected,NativeIncidenceEnvelope.scope_mem]
  rfl

#print axioms cell_membership
end SharpETH.Compact.NativeBucket

