import Paper7.DNNFOriginalPublicNamedCell

/-! A closed quadratic transition bound for the entire ordinary sorter
cell, including record generation and all head motion. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call

theorem flag_count : flags.gates=6:=by decide
theorem digit_count : payload.gates=7:=by decide

theorem total_rows (x y c d t a : ℕ) : (body x y c d t a).length=17*a+11:=by
  rw [row_count,flag_count,stride,digit_count];omega

theorem work_address (t a : ℕ) : maxAddress t a=t+15+9*a:=by
  unfold maxAddress arena startDigits flagBase stride
  rw [flag_count,digit_count];omega

theorem quadratic (t a : ℕ) : runtime t a≤100000*(t+a+1)^2 := by
  unfold runtime emitTime overhead_ overhead setupBudget perArgument Compare.bound Compare.unitBound flagCost Writer.cost Writer.job W
  simp only [work_address,startDigits,flagBase,arena,flag_count,stride,digit_count]
  ring_nf
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware.quadratic
