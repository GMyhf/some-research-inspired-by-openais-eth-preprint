import Paper7.DNNFOriginalPublicBagArena

/-! A sorted bag's producer can be called repeatedly. Its output is
appended to the same physical row stream, and its terminal head geometry
is the actual return state of the nested counter program. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Hardware
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def emission (slot a w q : ℕ):=Geometry.prepTime slot a w q+BagControl.cost (arena slot a w) a w q

theorem records (x slot a w q : ℕ) (out : List RecordSource.Sym) (fields : location x a q≤slot) :
    ∃n,n≤emission slot a w q ∧ Does generate (BagControl.record x slot 0 0 a w q out) n
      (BagControl.record x slot (location slot a w) (arena slot a w) a w 0
        (out++Compare.file (BagSource.localRows slot a w ⟨x,q⟩))) := by
  obtain ⟨u,hu,run⟩:=BagControl.generated x slot (location slot a w) (arena slot a w) a w q out fields le_rfl (BagSource.room ..)
  exact ⟨_,Nat.add_le_add_left hu _,Does.seq (parent_run 23 (Geometry.computed x slot a w q out)) run⟩

theorem emission_bound (slot a w q : ℕ) : emission slot a w q≤1000000*(slot+a+w+q+1)^5:=by
  apply Nat.le_trans _ (polynomial slot a w q)
  unfold emission runtime
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Hardware
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Hardware.records
