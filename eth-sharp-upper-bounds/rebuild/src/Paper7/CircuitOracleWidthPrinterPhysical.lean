import Paper7.CircuitOracleWidthReaderGate
import Paper7.CircuitOracleWidthPrinterCost

/-! An arbitrary actual ordinary width transducer is called on the
binary input length. Its result and the preserved row feed one fixed
ordinary parser and gate serializer. The output is the complete
single-gate file accepted by the original general circuit decoder. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.WidthMachine
open Preparation ReductionLanguages WordSimulation.MultiTape

def printer (H : Computes w) := Preparation.call (pair H) (output H) (warm Suffix.file)
def portFile (H : Computes w) : Fin (printer H).k := slot (output H) (port 13)
def emitTime (w : ℕ→ℕ) (n : ℕ) := Suffix.charge n (w n)+Gates.Lower.size (w n) n+4
def total (H : Computes w) (n : ℕ) := fileTime H n+1+emitTime w n

theorem post (w : ℕ→ℕ) (x : Input) : ∃t≤emitTime w x.1,
    let C:=run (warm Suffix.file).machine ((warm Suffix.file).initial (media w x)) t
    (warm Suffix.file).stopped C ∧ C.head (port 13)=0 ∧
      ∀z b,C.tape (port 13) z b=RawWriter.sourceCell (GatePrinter.output w x) z b := by
  obtain ⟨d,H,word⟩:=Suffix.emitted (Fields.bits x) (w x.1) (fun _=>false)
  obtain ⟨t,le,halt,zero,wrote⟩:=warmed H
  have bytes : Fields.word d.word=GatePrinter.output w x := congrArg Fields.word word
  have n : (Fields.bits x).length=x.1 := List.length_ofFn ..
  have size : d.word.length=Gates.Lower.size (w x.1) x.1 := by
    calc d.word.length=(Fields.word d.word).1 := rfl
         _ = _ := bytes ▸ Gates.Lower.file_size w x
  rw [size,n] at le
  exact ⟨t,le,halt,zero,fun z b=>(wrote z b).trans (congrArg (fun m=>RawWriter.sourceCell m z b) bytes)⟩

theorem physical (H : Computes w) : PrintsWithin (printer H) (portFile H) (GatePrinter.output w) (total H) := by
  intro x
  obtain ⟨t,le,h,zero,wrote⟩:=packed H x
  obtain ⟨s,ls,done,origin,cells⟩:=post w x
  obtain ⟨u,lu,stop,view,_⟩:=postcall (pair H) (warm Suffix.file) (output H) x (media w x) t s h zero wrote done
  obtain ⟨a,b⟩:=view (port 13)
  exact ⟨u,by unfold total;omega,stop,a.trans origin,fun z tr=>(congrArg (fun m=>m z tr) b).trans (cells z tr)⟩

theorem polynomial (H : Computes w) (W : PolyBound w) : PolyBound (total H) := by
  have C : PolyBound (fun n=>Suffix.charge n (w n)) :=
    (((((GatePrinter.parser_poly W).add (PolyBound.constant 1)).add
      (((PolyBound.constant 2).mul PolyBound.identity).add (PolyBound.constant 1))).add (PolyBound.constant 1)).add (GatePrinter.emission_poly W))
  exact (((cost H W).add (PolyBound.constant 1)).add
    ((C.add (Gates.Lower.polynomial_size W)).add (PolyBound.constant 4)))

end Paper7.CircuitLanguages.Relativized.Counter.WidthMachine
#print axioms Paper7.CircuitLanguages.Relativized.Counter.WidthMachine.physical
#print axioms Paper7.CircuitLanguages.Relativized.Counter.WidthMachine.polynomial
