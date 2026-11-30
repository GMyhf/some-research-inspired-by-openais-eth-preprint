import Paper7.NormalBarrierSparseWalshCITapeRadixExport
import Paper7.NormalBarrierSparseWalshCITapeRadixHost
import Paper7.NormalBarrierSparseWalshCITapeCoefficientFile

/-! Sequential composition of the actual radix core and the packed
two-bit exporter on its own data tapes. The counter tape may remain
at its true final position throughout export. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RadixInput
open WordSimulation.MultiTape QuotientRecovery.WalshTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def coreCtrl : Fin (TapeRadix.Native.reusable.q+1)→Bool := Fin.snoc TapeRadix.Native.reusable.entry_ false
def outputLayer:=Placement.machine (leftLayout 3 1) (.refl 4) Export.routine.machine
def proc:Loader.Processor:=⟨_,Sequential.machine TapeRadix.Native.sorter outputLayer Export.routine.entry_,
  Sequential.registers false coreCtrl Export.routine.entry_⟩

theorem initSort (xs:List TapeRadix.Record_) (k:ℕ):
    Loader.data proc (tokens (TapeRadix.file xs)) k=Sequential.leftState Export.routine.entry_ (TapeRadix.Native.sortFrame xs 0 k) := by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,rfl⟩
  funext i;fin_cases i <;>rfl

theorem exportStart (ys:List TapeRadix.Record_) (k:ℕ):
    Placement.restrict (leftLayout 3 1) (.refl 4) (Sequential.transfer Export.routine.entry_ (TapeRadix.Native.sortFrame ys k k))=
      Files.media (Files.dup (tokens (TapeRadix.file ys))) Export.routine.entry_ := by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext i;fin_cases i <;>rfl
  · funext i z j;fin_cases i <;>rfl

def sortedCost (k l:ℕ):=k*(9*l+16)+1+(4*l+4)
theorem sorted_run (k:ℕ) (xs:List TapeRadix.Record_) (keys:∀r∈xs,r.1.length=k) :
    let ys:=TapeRadix.file (TapeRadix.order xs k)
    ∃u≤sortedCost k (TapeRadix.file xs).length,∃dst:Config proc.q 4 4,
      run proc.machine (Loader.data proc (tokens (TapeRadix.file xs)) k) u=dst ∧
      Repeat.fetch proc.machine dst=none ∧ dst.head 2=0 ∧
      ∀z j,dst.tape 2 z j= symbol.put (Streaming.sym none (Export.bytes ys) z) j := by
  let rs:=TapeRadix.order xs k
  let ys:=TapeRadix.file rs
  let last:=TapeRadix.Native.sortFrame rs k k
  have size:ys.length=(TapeRadix.file xs).length:=(List.Perm.flatMap_right TapeRadix.row (TapeRadix.order_perm xs k)).length_eq
  obtain ⟨t,ct,phase,stop₁⟩:=TapeRadix.Native.executed k xs keys
  have term₁:Repeat.fetch TapeRadix.Native.sorter (run TapeRadix.Native.sorter (TapeRadix.Native.sortFrame xs 0 k) t)=none:=stop₁
  obtain ⟨v,cv,finish,stop₂⟩:=Export.exported ys
  let S:=run outputLayer (Sequential.transfer Export.routine.entry_ last) v
  have projection:Placement.restrict (leftLayout 3 1) (.refl 4) S=Files.media (Export.results ys) Export.routine.exit_:=by
    dsimp only [S,outputLayer];rw [Placement.run_exact,exportStart];exact finish
  have halt:Repeat.fetch outputLayer S=none:=(Placement.stopped_exact (leftLayout 3 1) (.refl 4) Export.routine.machine S).mpr (projection.symm ▸ stop₂)
  obtain ⟨u,cu,stop,eq_⟩:=Sequential.stopped_composition TapeRadix.Native.sorter outputLayer Export.routine.entry_ Export.routine.entry_
    (TapeRadix.Native.sortFrame xs 0 k) t v term₁ (by rw [phase];exact halt)
  rw [phase] at eq_
  let dst:=Sequential.rightState last.register S
  have result:run proc.machine (Loader.data proc (tokens (TapeRadix.file xs)) k) u=dst:=by rw [initSort];exact eq_
  refine ⟨u,by rw [size] at cv;dsimp only [sortedCost];omega,dst,result,?_,?_,?_⟩
  · change Repeat.fetch _ (Sequential.rightState last.register S)=none
    exact (Sequential.right_stopped ..).mpr halt
  · exact congrArg (fun C=>C.head 2) projection
  · intro z j;exact congrArg (fun C=>C.tape 2 z j) projection

end Paper7.NormalBarrier.SparseWalshCI.RadixInput
#print axioms Paper7.NormalBarrier.SparseWalshCI.RadixInput.sorted_run

