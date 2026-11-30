import Paper7.DNNFOriginalPublicSlotValues
import Paper7.WordMultiTapeFormulaFreshMemory

/-! The actual mutable record stream populates the entire row bitmap
without changing any original source or canonical bag cell. This
memory relation is maintained by all later truth-table passes. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.MaskTable
open WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter

def Ready (old now_ : ℤ→Bool) (b R w : ℕ):=
  (∀i<b,now_ i=old i) ∧ ∀j<w,∀r<R+R,now_ (address b R j r)=r.testBit j

theorem initial_masks (b R w t : Term d) (v : Fin d→ℕ) (m : ℤ→Bool)
    (room : b.eval v+w.eval v*(R.eval v+R.eval v)≤t.eval v) :
    Ready m (rows 0 m (((table b R w).compile t).rows v)) (b.eval v) (R.eval v) (w.eval v):=by
  let c:=table b R w
  have order:=table_range b R w v
  have len : (c.tasks v).length=w.eval v*(R.eval v+R.eval v):=by simpa only [List.length_map,List.length_range'] using congrArg List.length order
  have seed : agree (b.eval v) m (refMem m (b.eval v) (R.eval v)):=by
    intro i hi;simp only [refMem,Int.ofNat_le,if_neg (Nat.not_le_of_lt hi)]
  have correct:=table_ok m b R w v
  have cap : b.eval v+(c.tasks v).length≤t.eval v:=len ▸ room
  have res:=fresh_memory c v t m (refMem m (b.eval v) (R.eval v)) (b.eval v) (len.symm ▸ order)
    (fun a h=>(correct a h).1) (fun a h=>(correct a h).2) seed cap
  constructor
  · intro i hi;exact (res i (hi.trans_le (Nat.le_add_right ..))).trans (seed i hi).symm
  · intro j hj r hr
    have mul:=Nat.mul_le_mul_right (R.eval v+R.eval v) hj
    rw [Nat.succ_mul] at mul
    have ptr : address (b.eval v) (R.eval v) j r<b.eval v+(c.tasks v).length:=by rw [len];unfold address;omega
    exact (res _ ptr).trans (digit m (b.eval v) (R.eval v) j r hr)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.MaskTable
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.MaskTable.initial_masks
