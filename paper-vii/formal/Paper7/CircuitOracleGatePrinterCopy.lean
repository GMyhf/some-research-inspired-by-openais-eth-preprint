import Paper7.CircuitOracleGatePrinterBytes
import Paper7.CircuitOracleCounterPieces
import Paper7.CircuitOracleCounterInput

/-! Each actual source bit is written as an inline constant with its
own tag. The fixed two-phase scanner touches each original input cell
twice and leaves all arithmetic register tapes intact. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.GatePrinter

def scanConstants (r : ℕ) : Code r 2 := ⟨0,0,fun pc s=>
  if pc=0 then if s.present then .move ⟨1,.stay,fun _=>.stay,some false⟩ else .stop
  else .move ⟨0,.right,fun _=>.stay,some s.value⟩⟩

def copied (x : ReductionLanguages.Input) (regs : Fin r→ℕ) (out : Word) (i : ℕ) : Data r :=
  ⟨i,regs,out++((sourceWord x).take i).flatMap constant⟩

theorem copy_step (x : ReductionLanguages.Input) (A : Word→Bool) (regs : Fin r→ℕ) (out : Word)
    (i : ℕ) (inside : i<x.1) :
    tick (scanConstants r) x A (tick (scanConstants r) x A ((copied x regs out i).atPC 0))=
      (copied x regs out (i+1)).atPC 0 := by
  have len : i<(sourceWord x).length := by simpa [sourceWord] using inside
  have b : (sourceWord x)[i]=x.2 ⟨i,inside⟩ := List.getElem_ofFn ..
  have v := at_cell x i inside
  simp [scanConstants,tick,copied,Data.atPC,snapshot,v,edit,Move.int,Move.code,WordSimulation.MultiTape.displacement,
    emit,Move.nat,List.take_succ_eq_append_getElem len,List.flatMap_append,constant,b]

theorem copy_run (x : ReductionLanguages.Input) (A : Word→Bool) (regs : Fin r→ℕ) (out : Word) :
    Runs (.ofCode (scanConstants r)) x A ⟨0,regs,out⟩ ⟨x.1,regs,out++(sourceWord x).flatMap constant⟩ (2*x.1) := by
  let init : Data r := ⟨0,regs,out⟩
  have run (i : ℕ) (hi : i≤x.1) : steps (scanConstants r) x A (init.atPC 0) (2*i)=(copied x regs out i).atPC 0 := by
    induction i with
    | zero=>simp [steps,copied,init]
    | succ i ih=>
      rw [Nat.mul_succ,steps,steps,ih (by omega)]
      exact copy_step x A regs out i (by omega)
  refine ⟨(0:Fin 2),2*x.1,le_rfl,?_,?_⟩
  · have all := run x.1 le_rfl
    have full : (sourceWord x).take x.1=sourceWord x := List.take_of_length_le (by simp [sourceWord])
    simpa only [copied,full] using all
  · change (scanConstants r).fetch 0 _=.stop
    simp [scanConstants,snapshot,Data.atPC,after_cell]

end Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.copy_run
