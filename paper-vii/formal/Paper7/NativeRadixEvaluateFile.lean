import Paper7.NativeRadixEvaluateProgram
import Paper7.NativeMonicHornerFile

namespace Paper7.NativeRadixEvaluate
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeComplexity.IntegerWeightCode

def params (b w N:ℕ):Fin 3→ℕ:=![b,w,N]
def dataEnd:Term 3:=(Term.var 1).times (.var 2)
def answerT:Term 3:=answer (.var 1) dataEnd
@[irreducible] def routine:Family 3:=program (.var 0) (.var 1) (.constant 0) (.var 2) dataEnd
def source (b w N:ℕ) (c:ℕ→ℤ):Input:=RawFamily.binarySource (by decide:3≤252) (params b w N)
  (NativeMonicHorner.dataFile w N c)

theorem routine_value (b w N:ℕ) (c:ℕ→ℤ):
    view (rows 0 (memory (NativeMonicHorner.dataFile w N c)) (routine.rows (params b w N)))
      (answerT.eval (params b w N)) w=
        encode w (evalDigits ((2^b:ℕ):ℤ) ((List.range N).map c):Word w):=by
  have end_:dataEnd.eval (params b w N)=w*N:=by
    simp only [dataEnd,Term.times_value,Term.eval,params,Matrix.cons_val]
  have ready:∀j<N,view (memory (NativeMonicHorner.dataFile w N c)) (w*j) w=encode w (c j:Word w):=by
    intro j hj
    have h:=NativeMoment.blocks_field w N 0 j (fun j=>encode w (c j:Word w))
      (fun _=>encode_length _) (memory (NativeMonicHorner.dataFile w N c)) hj (memory_view _)
    simpa only [Nat.zero_add] using h
  have result:=computed (.var 0:Term 3) (.var 1) (.constant 0) (.var 2) dataEnd
    (params b w N) (memory (NativeMonicHorner.dataFile w N c)) c
  simp only [end_] at result
  simp only [Term.eval,params,Matrix.cons_val] at result
  have h:=result (by omega) (fun j hj=>by simpa only [Nat.zero_add] using ready j hj)
  rw [routine]
  exact h.1

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
      ∀b w N:ℕ,∀c:ℕ→ℤ,Fields.bits (f (source b w N c))=
        encode w (evalDigits ((2^b:ℕ):ℤ) ((List.range N).map c):Word w):=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) answerT (.var 1)
  exact ⟨D,o,f,A,e,run_,fun b w N c=>(out (params b w N) _).trans (routine_value b w N c)⟩

theorem source_length (b w N:ℕ) (c:ℕ→ℤ):
    (source b w N c).1=8*(b+w+N+N*w+1):=by
  change (RawFamily.file (params b w N) (NativeMonicHorner.dataFile w N c)).length*8=_
  simp only [RawFamily.file,RawFamily.header,params,List.length_append,List.length_replicate,
    List.length_map,List.length_nil,List.length_singleton,Nat.zero_add,NativeMonicHorner.dataFile_length]
  change (b+w+N+N*w+1)*8=_
  ring

theorem exact_value (b N:ℕ) (c:ℕ→ℤ) (bounds:∀j<N,2*(c j).natAbs<2^b):
    let w:=b*N+1
    let z:=evalDigits ((2^b:ℕ):ℤ) ((List.range N).map c)
    NativeIntegerCRT.centered (2^w) ((z:Word w).val)=z:=by
  let z:=evalDigits ((2^b:ℕ):ℤ) ((List.range N).map c)
  have bound:2*z.natAbs<2^(b*N):=by
    have h:=NativeSignedRadix.encoded_bound (2^b) ((List.range N).map c) (by
      intro x hx
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
      exact bounds j (List.mem_range.mp hj))
    simpa only [List.length_map,List.length_range,←pow_mul] using h
  have big:2*z.natAbs<2^(b*N+1):=bound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  apply NativeIntegerCRT.centered_unique _ _ z (ZMod.val_lt _) big
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]

end Paper7.NativeRadixEvaluate
#print axioms Paper7.NativeRadixEvaluate.ordinary
#print axioms Paper7.NativeRadixEvaluate.exact_value
