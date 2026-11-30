import Paper7.NativeRadixProgram
import Paper7.AlgebraPermissionExposedSliceFile

namespace Paper7.NativeSignedRadix
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeComplexity.IntegerWeightCode

def params (k w N:ℕ):Fin 3→ℕ:=![k,w,N]
def inputWidth:Term 3:=total (.var 0) (.var 2)
def outputAt:Term 3:=resultAt (.var 0) (.var 2) inputWidth
def outputWidth:Term 3:=(Term.var 1).times (.var 2)
@[irreducible] def routine:Family 3:=decodeProgram (.var 0) (.var 1) (.var 2) (.constant 0) inputWidth
def source (k w N:ℕ) (z:ℤ):Input:=RawFamily.binarySource (by decide:3≤252) (params k w N)
  (encode ((k+1)*N) (z:Word ((k+1)*N)))
def file (w N:ℕ) (c:ℕ→ℤ):List Bool:=NativeMoment.blocks N (fun j=>encode w (c j:Word w))

theorem routine_value (k w N:ℕ) (c:ℕ→ℤ) (small:∀j<N,(c j).natAbs<2^k):
    let xs:=encode ((k+1)*N) (evalDigits ((2^(k+1):ℕ):ℤ) ((List.range N).map c):Word ((k+1)*N))
    view (rows 0 (memory xs) (routine.rows (params k w N))) (outputAt.eval (params k w N))
      (outputWidth.eval (params k w N))=file w N c:=by
  let xs:=encode ((k+1)*N) (evalDigits ((2^(k+1):ℕ):ℤ) ((List.range N).map c):Word ((k+1)*N))
  have width:inputWidth.eval (params k w N)=(k+1)*N:=by
    simp only [inputWidth,total,Term.times_value,Term.plus,Term.eval,Bin.eval,params,Matrix.cons_val]
  have hit:=decoded (.var 0:Term 3) (.var 1) (.var 2) (.constant 0) inputWidth
    (params k w N) (memory xs) c
  simp only [width] at hit
  simp only [Term.eval,params,Matrix.cons_val] at hit
  have raw:view (memory xs) 0 ((k+1)*N)=xs:=by
    have h:=memory_view xs
    rw [encode_length] at h
    exact h
  have result:=hit small (by omega) raw
  rw [routine]
  have len:outputWidth.eval (params k w N)=N*w:=by
    simp only [outputWidth,Term.times_value,Term.eval,params,Matrix.cons_val]
    ring
  dsimp only
  rw [len]
  exact NativeFixedBlocks.collected w N _ _ _ result.2

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
      ∀k w N:ℕ,∀c:ℕ→ℤ,(∀j<N,(c j).natAbs<2^k)→
        Fields.bits (f (source k w N (evalDigits ((2^(k+1):ℕ):ℤ) ((List.range N).map c))))=file w N c:=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) outputAt outputWidth
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro k w N c small
  exact (out (params k w N) _).trans (routine_value k w N c small)

theorem source_length (k w N:ℕ) (z:ℤ):
    (source k w N z).1=8*(k+w+N+(k+1)*N+1):=by
  change (RawFamily.file (params k w N) (encode ((k+1)*N) (z:Word ((k+1)*N)))).length*8=_
  simp only [RawFamily.file,RawFamily.header,params,List.length_append,List.length_replicate,
    List.length_map,List.length_nil,List.length_singleton,Nat.zero_add,encode_length]
  change (k+w+N+(k+1)*N+1)*8=_
  ring

end Paper7.NativeSignedRadix
#print axioms Paper7.NativeSignedRadix.ordinary
