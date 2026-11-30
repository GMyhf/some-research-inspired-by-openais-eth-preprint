import Paper7.DNNFOriginalPublicSortedBag

/-! Closed polynomial transition bound for an entire original raw bag. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Hardware
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

theorem monotone (L a w q N : ℕ) (l : L≤N) (b : a≤N) (v : w≤N) (n : q≤N) :
    runtime L a w q≤runtime N N N N:=by
  unfold runtime arena Geometry.prepTime productTime BagControl.cost BagControl.job InsertCode.cost SeedCode.cost
    SweepControl.cost SweepControl.job BagScan.Writer.price Cell.Packed.Hardware.cost Cell.Packed.Hardware.overhead_
    Cell.Packed.Hardware.flagsFee Cell.Packed.Writer.cost Cell.Packed.Writer.job
    Cell.Hardware.emitTime Cell.Hardware.overhead_ Compare.bound Compare.unitBound Cell.Hardware.flagCost Cell.Writer.cost Cell.Writer.job
    overhead setupBudget perArgument rowNumber ceiling Cell.Packed.Hardware.bound
  simp only [Cell.Hardware.work_address,Cell.startDigits,Cell.flagBase,Cell.arena,Cell.stride,Cell.Hardware.flag_count,Cell.Hardware.digit_count,location]
  gcongr <;> simp only [Nat.add_zero] <;> gcongr

theorem polynomial (L a w q : ℕ) : runtime L a w q≤1000000*(L+a+w+q+1)^5:=by
  let N:=L+a+w+q
  have boxed:=monotone L a w q N (by dsimp [N];omega) (by dsimp [N];omega) (by dsimp [N];omega) (by dsimp [N];omega)
  apply boxed.trans
  change runtime N N N N≤1000000*(N+1)^5
  unfold runtime arena Geometry.prepTime productTime BagControl.cost BagControl.job InsertCode.cost SeedCode.cost
    SweepControl.cost SweepControl.job BagScan.Writer.price Cell.Packed.Hardware.cost Cell.Packed.Hardware.overhead_
    Cell.Packed.Hardware.flagsFee Cell.Packed.Writer.cost Cell.Packed.Writer.job
    Cell.Hardware.emitTime Cell.Hardware.overhead_ Compare.bound Compare.unitBound Cell.Hardware.flagCost Cell.Writer.cost Cell.Writer.job
    overhead setupBudget perArgument rowNumber ceiling Cell.Packed.Hardware.bound
  simp only [Cell.Hardware.work_address,Cell.startDigits,Cell.flagBase,Cell.arena,Cell.stride,Cell.Hardware.flag_count,Cell.Hardware.digit_count,location,Cell.Hardware.W]
  ring_nf
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Hardware
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Hardware.polynomial
