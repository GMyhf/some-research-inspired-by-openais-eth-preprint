import Paper7.PrecisionTransportPublicFrame
import Paper7.NativeHermiteCommonCost

/-! The active graph file itself computes the printed mesh and then
the integer ratio for the requested local jet. No inverse polynomial
weight, reconstructed address, or numerical coefficient is an input. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile
open NativeHermiteMachine NativeHermiteMachine.Mesh NativeHermiteMachine.Coefficients NativeMesh NativeDfsSchedule.Point.Menu
  NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
theorem on_graph:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun N=>C*(N+1)^e) ∧
    ∀(v:Fin 8→ℕ) (raw:List Bool),0<v 4→v 4≤v 3→NativePrinted.leafThreshold (v 3) (v 3/v 4).log2<v 0→0<(v 3/v 4).log2→
    let a:=NativePrinted.exponent (v 3/v 4).log2 (v 5);let u:=NativePrinted.levels (v 3/v 4).log2 (v 5)
    ∀i:Index a u (v 0),v 6=i.1.val.val→v 7=i.2.val→
      let bits:=Fields.bits (f (RawFamily.binarySource (by decide:8≤252) v raw));let W:=bitWidth i
      (readSigned W (bits.take W),readSigned W (bits.drop W))=(left (M:=v 0) i.1 i.2.val,right (M:=v 0) i.1 i.2.val) ∧
      evaluatedPole W (readSigned W (bits.take W)) (readSigned W (bits.drop W))=pole (coefficient (v 0) i.1 i.2):=by
  obtain ⟨D,o,f,C,e,clk,schedule_⟩:=scheduled
  obtain ⟨E,p,g,B,d,clock_,cells⟩:=records
  obtain ⟨A,b,combo⟩:=NativeGraphProgram.composed clk clock_
  refine ⟨_,_,_,A,b,combo,?_⟩;intro v raw pos room active logpos a u i at_ ord bits W
  have call:=schedule_ v raw pos room active logpos i.1 at_
  rw [ord] at call
  have equal:bits=Fields.bits (g (source_ i)):=congrArg (fun x=>Fields.bits (g x)) call
  rw [equal];exact cells i
end Paper7.NativeRow.PublicFile
#print axioms Paper7.NativeRow.PublicFile.on_graph
