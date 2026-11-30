import Paper7.NativeRationalPrimePairOutput
import Paper7.NativeAKSRawFrame

namespace Paper7.NativeRationalPrimePairFile
open NativeBinary NativeRationalPrimePair NativeRationalPrimeStar WordSimulation.MultiTape
  CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

@[irreducible] def routine:Family 1:=outputProgram (.var 0)
def out:Term 1:=outputAt (.var 0)
def lengthT:Term 1:=outputLength (.var 0)

theorem routine_value (L N:ℕ) (size:N<2^L):
    view (rows 0 (memory (NativeAKSFile.rawFile L N)) (routine.rows (NativeAKSFile.params L)))
      (out.eval (NativeAKSFile.params L)) (lengthT.eval (NativeAKSFile.params L))=pairBits L N:=by
  have len:(NativeAKSFile.rawFile L N).length=L:=by
    simp only [NativeAKSFile.rawFile,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have raw:view (memory (NativeAKSFile.rawFile L N)) 0 L=(BitStream.low L N []).reverse:=by
    have r:=memory_view (NativeAKSFile.rawFile L N)
    rw [len] at r
    exact r
  rw [routine]
  exact output (Term.var (0:Fin 1)) (NativeAKSFile.params L) _ N size raw

theorem framed_ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun M=>C*(M+1)^e) ∧
      ∀L N:ℕ,N<2^L → Fields.bits (f (NativeAKSFile.source L N))=pairBits L N:=by
  obtain ⟨D,o,f,C,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) out lengthT
  exact ⟨D,o,f,C,e,run_,fun L N size=>(out (NativeAKSFile.params L) _).trans (routine_value L N size)⟩

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun M=>C*(M+1)^e) ∧
      ∀L N:ℕ,N<2^L → Fields.bits (f (Fields.word ((BitStream.low L N []).reverse)))=pairBits L N:=by
  obtain ⟨A,a,f,C,e,pf,first⟩:=NativeAKSRawFrame.ordinary
  obtain ⟨B,b,g,K,d,pg,last⟩:=framed_ordinary
  obtain ⟨J,k,composed⟩:=PermissionExposedPairFilter.compose_poly pf pg
  refine ⟨call A a B,slot a b,g∘f,J,k,composed,?_⟩
  intro L N size
  simp only [Function.comp_apply,first,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  exact last L N size

theorem original_center:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun M=>C*(M+1)^e) ∧
      ∀d:ℕ,∀σ:Fin d→Bool,
        Fields.bits (f (Fields.word (List.ofFn σ)))=
          (false::(BitStream.low (d+1) (center σ).num.natAbs []).reverse)++
            (false::(BitStream.low (d+1) (center σ).den []).reverse):=by
  obtain ⟨D,o,f,C,e,run_,result⟩:=ordinary
  refine ⟨D,o,f,C,e,run_,?_⟩
  intro d σ
  rw [address_word]
  have r:=result d (FiniteThreshold.number σ) (FiniteThreshold.number_lt σ)
  rw [(normalized σ).1,(normalized σ).2]
  exact r

end Paper7.NativeRationalPrimePairFile
#print axioms Paper7.NativeRationalPrimePairFile.original_center
