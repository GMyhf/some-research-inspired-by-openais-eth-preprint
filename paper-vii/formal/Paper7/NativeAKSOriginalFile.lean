import Paper7.NativeAKSRawFrame

namespace Paper7.NativeAKSOriginalFile
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun M=>C*(M+1)^e) ∧
      ∀L N:ℕ,N<2^L → Fields.bits (f (Fields.word ((BitStream.low L N []).reverse)))=[decide N.Prime]:=by
  obtain ⟨A,a,f,C,e,pf,first⟩:=NativeAKSRawFrame.ordinary
  obtain ⟨B,b,g,K,d,pg,last⟩:=NativeAKSFile.ordinary
  obtain ⟨J,k,composed⟩:=PermissionExposedPairFilter.compose_poly pf pg
  refine ⟨call A a B,slot a b,g∘f,J,k,composed,?_⟩
  intro L N size
  simp only [Function.comp_apply,first,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  exact last L N size

end Paper7.NativeAKSOriginalFile
#print axioms Paper7.NativeAKSOriginalFile.ordinary
