import Paper7.NativeAKSBinaryInput
import Paper7.NativeMonicHornerFile

namespace Paper7.NativeAKSFile
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def params (L:ℕ):Fin 1→ℕ:=![L]
def rawFile (L N:ℕ):List Bool:=(BitStream.low L N []).reverse
def source (L N:ℕ):Input:=RawFamily.binarySource (by decide:1≤252) (params L) (rawFile L N)
def outputT:Term 1:=NativeAKSBinaryInput.outputT (.var 0)
@[irreducible] def routine:Family 1:=NativeAKSBinaryInput.program (.var 0)

theorem routine_value (L N:ℕ) (size:N<2^L):
    view (rows 0 (memory (rawFile L N)) (routine.rows (params L))) (outputT.eval (params L)) 1=[decide N.Prime]:=by
  have len:(rawFile L N).length=L:=by
    simp only [rawFile,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have raw:view (memory (rawFile L N)) 0 L=(BitStream.low L N []).reverse:=by
    have h:=memory_view (rawFile L N)
    rw [len] at h
    exact h
  have run_:=NativeAKSBinaryInput.checked (Term.var (0:Fin 1)) (params L) (memory (rawFile L N)) N size raw
  rw [routine]
  change [rows 0 (memory (rawFile L N)) ((NativeAKSBinaryInput.program (.var 0)).rows (params L)) (outputT.eval (params L))]=_
  exact congrArg (fun b:Bool=>[b]) run_.2

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun M=>C*(M+1)^e) ∧
      ∀L N:ℕ,N<2^L → Fields.bits (f (source L N))=[decide N.Prime]:=by
  obtain ⟨D,o,f,C,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) outputT (.constant 1)
  exact ⟨D,o,f,C,e,run_,fun L N size=>(out (params L) _).trans (routine_value L N size)⟩

theorem source_length (L N:ℕ):(source L N).1=8*(2*L+1):=by
  change (RawFamily.file (params L) (rawFile L N)).length*8=_
  simp only [RawFamily.file,RawFamily.header,params,rawFile,List.length_append,List.length_replicate,
    List.length_map,List.length_reverse,List.length_nil,List.length_singleton,Nat.zero_add,
    BitStream.low_length,Nat.add_zero]
  change (L+L+1)*8=_
  ring

end Paper7.NativeAKSFile
#print axioms Paper7.NativeAKSFile.ordinary
