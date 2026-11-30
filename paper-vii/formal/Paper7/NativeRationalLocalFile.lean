import Paper7.NativeRationalLocalValue
import Paper7.NativePositiveOutput
import Paper7.NativeMonicHornerFile

noncomputable section
namespace Paper7.NativeRationalLocalFile
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def params (P b:ℕ):Fin 2→ℕ:=![P,b]
def dataEnd:Term 2:=(.constant 2:Term 2).times (.var 0)
def rawT:Term 2:=NativeRationalLocalProgram.output (.var 0) dataEnd
def outputT:Term 2:=rawT.plus (.var 0)
def lengthT:Term 2:=(.var 0:Term 2).plus (.constant 1)
@[irreducible] def first:Family 2:=NativeRationalLocalProgram.program (.var 1) (.var 0) (.constant 0) (.var 0) dataEnd
@[irreducible] def routine:Family 2:=.seq first (NativePositiveOutput.family (.var 0) rawT outputT)
def rawFile (P:ℕ) (A:ℤ) (D:ℕ):List Bool:=encode P (A:Word P)++BitStream.low P D []
def source (P b:ℕ) (A:ℤ) (D:ℕ):Input:=RawFamily.binarySource (by decide:2≤252) (params P b) (rawFile P A D)
def result (P b:ℕ) (A:ℤ) (D:ℕ):List Bool:=
  false::(BitStream.low P (NativeRationalLocalProgram.value P b A D).val []).reverse

theorem fields (P:ℕ) (A:ℤ) (D:ℕ):
    let m:=memory (rawFile P A D)
    view m 0 P=encode P (A:Word P) ∧ view m P P=BitStream.low P D []:=by
  have h:=view_split (memory (rawFile P A D)) 0 (encode P (A:Word P)) (BitStream.low P D []) (memory_view _)
  simpa only [encode_length,BitStream.low_length,List.length_nil,Nat.add_zero,Nat.zero_add] using h

theorem routine_value (P b:ℕ) (A:ℤ) (D:ℕ) (positive:0<D) (height:D≤2^b) (wide:b<P):
    view (rows 0 (memory (rawFile P A D)) (routine.rows (params P b)))
      (outputT.eval (params P b)) (lengthT.eval (params P b))=result P b A D:=by
  let v:=params P b
  let m:=memory (rawFile P A D)
  let one:=rows 0 m (first.rows v)
  have dv:dataEnd.eval v=2*P:=by simp only [dataEnd,Term.times_value,Term.eval];rfl
  have wv:(Term.var (0:Fin 2)).eval v=P:=rfl
  have bv:(Term.var (1:Fin 2)).eval v=b:=rfl
  have input:=fields P A D
  have core:=NativeRationalLocalProgram.canonical (.var 1:Term 2) (.var 0) (.constant 0) (.var 0) dataEnd v m
  rw [wv,bv,dv] at core
  have hit:=core A D positive height wide (by change 0+P≤2*P;omega) (by omega) input.1 input.2
  have word:view one (rawT.eval v) P=BitStream.low P (NativeRationalLocalProgram.value P b A D).val []:=by
    dsimp only [one]
    rw [first]
    exact hit.2
  have out:=NativePositiveOutput.written (.var 0:Term 2) rawT outputT v one
    (NativeRationalLocalProgram.value P b A D).val (by exact le_rfl) word
  rw [wv] at out
  rw [routine,Family.rows,rows_append]
  exact out.2

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun N=>C*(N+1)^e) ∧
      ∀P b:ℕ,∀A:ℤ,∀d:ℕ,0<d→d≤2^b→b<P→
        Fields.bits (f (source P b A d))=result P b A d:=by
  obtain ⟨D,o,f,C,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) outputT lengthT
  exact ⟨D,o,f,C,e,run_,fun P b A d positive height wide=>(out (params P b) _).trans
    (routine_value P b A d positive height wide)⟩

theorem source_length (P b:ℕ) (A:ℤ) (D:ℕ):(source P b A D).1=8*(3*P+b+1):=by
  change (RawFamily.file (params P b) (rawFile P A D)).length*8=_
  simp only [RawFamily.file,RawFamily.header,params,rawFile,List.length_append,List.length_replicate,
    List.length_map,List.length_nil,List.length_singleton,Nat.zero_add,encode_length,BitStream.low_length,Nat.add_zero]
  change (P+b+(P+P)+1)*8=_
  ring

end Paper7.NativeRationalLocalFile
#print axioms Paper7.NativeRationalLocalFile.ordinary
#print axioms Paper7.NativeRationalLocalFile.source_length
