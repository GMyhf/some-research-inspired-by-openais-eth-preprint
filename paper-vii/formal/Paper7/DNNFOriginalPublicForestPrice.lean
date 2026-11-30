import Paper7.DNNFOriginalPublicForestMachine

/-! A single closed polynomial accounts for both grammar traversals, the
complete generated row stream, compilation, rewinds and evaluation. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

theorem boxed (L a w N : ℕ) (l : L≤N) (d : a≤N) (s : w≤N) : actualTime L a w≤actualTime N N N:=by
  unfold actualTime cap after stepSize budget returnWork productTime overhead setupBudget perArgument factor
  simp only [Nat.zero_mul,Nat.add_zero]
  gcongr

theorem closed_price (L a w : ℕ) : actualTime L a w≤10^19*(L+a+w+1)^16:=by
  let N:=L+a+w
  apply (boxed L a w N (by dsimp [N];omega) (by dsimp [N];omega) (by dsimp [N];omega)).trans
  change actualTime N N N≤10^19*(N+1)^16
  unfold actualTime cap after stepSize budget returnWork productTime overhead setupBudget perArgument factor
  ring_nf
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.closed_price
