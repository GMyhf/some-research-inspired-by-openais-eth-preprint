import Paper7.NativeMonicHornerProgram
import Paper7.AlgebraPermissionExposedSliceFile

namespace Paper7.NativeMonicHorner
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def extension (c:Fin (n+1)→ℤ) (j:ℕ):ℤ:=if h:j<n+1 then c ⟨j,h⟩ else 0
def coefficients (w n:ℕ) (c:Fin (n+1)→ℤ):List Bool:=
  NativeMoment.blocks (n+1) (fun j=>encode w (extension c j:Word w))
def dataFile (w len:ℕ) (z:ℕ→ℤ):List Bool:=NativeMoment.blocks len (fun j=>encode w (z j:Word w))
def rawFile (w n len:ℕ) (c:Fin (n+1)→ℤ) (z:ℕ→ℤ):List Bool:=coefficients w n c++dataFile w len z

theorem coefficients_length (w n:ℕ) (c:Fin (n+1)→ℤ):(coefficients w n c).length=(n+1)*w:=
  NativeMoment.blocks_length w (n+1) _ (fun _=>encode_length _)
theorem dataFile_length (w len:ℕ) (z:ℕ→ℤ):(dataFile w len z).length=len*w:=
  NativeMoment.blocks_length w len _ (fun _=>encode_length _)
theorem rawFile_length (w n len:ℕ) (c:Fin (n+1)→ℤ) (z:ℕ→ℤ):
    (rawFile w n len c z).length=(n+1+len)*w:=by
  rw [rawFile,List.length_append,coefficients_length,dataFile_length]
  ring

theorem rawFile_words (w n len:ℕ) (c:Fin (n+1)→ℤ) (z:ℕ→ℤ):
    let m:=memory (rawFile w n len c z)
    (∀j:Fin (n+1),view m (w*j.val) w=encode w (c j:Word w)) ∧
    ∀j<len,view m (w*(n+1)+w*j) w=encode w (z j:Word w):=by
  let m:=memory (rawFile w n len c z)
  obtain ⟨left_,right_⟩:=view_split m 0 (coefficients w n c) (dataFile w len z) (memory_view _)
  constructor
  · intro j
    have h:=NativeMoment.blocks_field w (n+1) 0 j.val (fun i=>encode w (extension c i:Word w))
      (fun _=>encode_length _) m j.isLt left_
    simpa only [Nat.zero_add,extension,dif_pos j.isLt] using h
  · intro j hj
    have h:=NativeMoment.blocks_field w len (0+(coefficients w n c).length) j (fun i=>encode w (z i:Word w))
      (fun _=>encode_length _) m hj right_
    simpa only [Nat.zero_add,coefficients_length,Nat.mul_comm (n+1) w] using h

def params (w n len:ℕ):Fin 3→ℕ:=![w,n,len]
def dataTerm:Term 3:=(Term.var 0).times ((Term.var 1).plus (.constant 1))
def accTerm_:Term 3:=(Term.var 0).times (((Term.var 1).plus (.constant 1)).plus (.var 2))
def resultLength:Term 3:=(Term.var 0).times ((Term.var 1).plus (.constant 1))
@[irreducible] def routine:Family 3:=program (.var 0) (.var 1) (.constant 0) accTerm_ dataTerm (.var 2)
def source (w n len:ℕ) (c:Fin (n+1)→ℤ) (z:ℕ→ℤ):Input:=
  RawFamily.binarySource (by decide:3≤252) (params w n len) (rawFile w n len c z)
def resultFile (w n len:ℕ) (c:Fin (n+1)→ℤ) (z:ℕ→ℤ):List Bool:=
  coefficients w n (reduce c ((List.range len).map z))

theorem routine_value (w n len:ℕ) (c:Fin (n+1)→ℤ) (z:ℕ→ℤ):
    view (rows 0 (memory (rawFile w n len c z)) (routine.rows (params w n len)))
      (accTerm_.eval (params w n len)) (resultLength.eval (params w n len))=resultFile w n len c z:=by
  have raw:=rawFile_words w n len c z
  have value:=program_computed (.var 0:Term 3) (.var 1) (.constant 0) accTerm_ dataTerm (.var 2)
    (params w n len) (memory (rawFile w n len c z)) c z
  have accv:accTerm_.eval (params w n len)=w*(n+1+len):=by
    simp only [accTerm_,params,Term.times_value,Term.plus,Term.eval,Bin.eval,Matrix.cons_val]
  have datav:dataTerm.eval (params w n len)=w*(n+1):=by
    simp only [dataTerm,params,Term.times_value,Term.plus,Term.eval,Bin.eval,Matrix.cons_val]
  have lenv:resultLength.eval (params w n len)=w*(n+1):=by
    simp only [resultLength,params,Term.times_value,Term.plus,Term.eval,Bin.eval,Matrix.cons_val]
  simp only [accv,datav] at value
  simp only [Term.eval,params,Matrix.cons_val] at value
  have fit:0+w*(n+1)≤w*(n+1+len):=by simp only [Nat.mul_add];omega
  have place:w*(n+1)+w*len≤w*(n+1+len):=by simp only [Nat.mul_add];exact le_rfl
  have hit:=value fit place (fun j=>by simpa only [Nat.zero_add] using raw.1 j) raw.2
  rw [routine,lenv,accv,Nat.mul_comm w (n+1)]
  dsimp only [resultFile,coefficients]
  apply NativeFixedBlocks.collected
  intro j hj
  simpa only [extension,dif_pos hj] using hit.2 ⟨j,hj⟩

theorem source_length (w n len:ℕ) (c:Fin (n+1)→ℤ) (z:ℕ→ℤ):
    (source w n len c z).1=8*(w+n+len+(n+1+len)*w+1):=by
  change (RawFamily.file (params w n len) (rawFile w n len c z)).length*8=_
  simp only [RawFamily.file,RawFamily.header,params,List.length_append,List.length_replicate,
    List.length_map,List.length_nil,List.length_singleton,Nat.zero_add,rawFile_length]
  change (w+n+len+(n+1+len)*w+1)*8=_
  ring

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
      ∀w n len:ℕ,∀c:Fin (n+1)→ℤ,∀z:ℕ→ℤ,
        Fields.bits (f (source w n len c z))=resultFile w n len c z:=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) accTerm_ resultLength
  exact ⟨D,o,f,A,e,run_,fun w n len c z=>(out (params w n len) (rawFile w n len c z)).trans (routine_value w n len c z)⟩

end Paper7.NativeMonicHorner
#print axioms Paper7.NativeMonicHorner.ordinary
