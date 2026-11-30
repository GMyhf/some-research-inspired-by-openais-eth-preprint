import Paper7.NativeIntegerResidueInput
import Paper7.NativeRationalOutputState

set_option maxHeartbeats 1600000

namespace Paper7.NativeRationalIntegerFile
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def params (B H n:ℕ):Fin 3→ℕ:=![B,H,n]
def arguments:Fin 2→Term 3:=![.var 0,.var 1]
def precisionT:Term 3:=Family.Window.term arguments NativeRationalOutputFile.precisionT
def widthT:Term 3:=Family.Window.term arguments NativeRationalOutputFile.widthT
def outputT:Term 3:=Family.Window.term arguments NativeRationalOutputFile.outputT
def lengthT:Term 3:=Family.Window.term arguments NativeRationalOutputFile.sizeT
@[irreducible] def first:Family 3:=NativeIntegerResidueInput.program precisionT widthT (.var 2)
@[irreducible] def second:Family 3:=Family.Window.place NativeRationalOutputFile.routine arguments (.constant 0)
@[irreducible] def routine:Family 3:=.seq first second
def rawFile (n:ℕ) (I:ℤ):List Bool:=PermissionDivisionSign.neg I::(BitStream.low n I.natAbs []).reverse
def source (B H n:ℕ) (I:ℤ):Input:=RawFamily.binarySource (by decide:3≤252) (params B H n) (rawFile n I)
def residue (B H:ℕ) (I:ℤ):ℕ:=(I:Word (NativeRationalOutputFile.precision B H)).val

theorem arguments_value (B H n:ℕ):Family.Window.args arguments (params B H n)=NativeRationalOutputFile.params B H:=by
  funext i
  fin_cases i <;>rfl

theorem fields (n:ℕ) (I:ℤ):
    let m:=memory (rawFile n I)
    m 0=PermissionDivisionSign.neg I ∧ view m 1 n=(BitStream.low n I.natAbs []).reverse:=by
  have h:=memory_view (rawFile n I)
  have len:(rawFile n I).length=n+1:=by
    simp only [rawFile,List.length_cons,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  rw [len,view] at h
  exact List.cons.inj h

theorem routine_value (B H n:ℕ) (I:ℤ) (small:I.natAbs<2^n):
    view (rows 0 (memory (rawFile n I)) (routine.rows (params B H n)))
      (outputT.eval (params B H n)) (lengthT.eval (params B H n))=
      NativeRationalRescale.result (NativeRational.wordWidth (NativeRationalOutputFile.precision B H)) H
        (NativeRationalOutputFile.selected B H (residue B H I)):=by
  let v:=params B H n
  let m:=memory (rawFile n I)
  let one:=rows 0 m (first.rows v)
  have pv:precisionT.eval v=NativeRationalOutputFile.precision B H:=by
    rw [precisionT,Family.Window.term_value,arguments_value]
    rfl
  have wv:widthT.eval v=NativeRational.wordWidth (NativeRationalOutputFile.precision B H):=by
    rw [widthT,Family.Window.term_value,arguments_value,NativeRationalOutputFile.width_value]
  have nv:(Term.var (2:Fin 3)).eval v=n:=rfl
  have input:=fields n I
  have convert:=NativeIntegerResidueInput.computed precisionT widthT (.var 2:Term 3) v m
  rw [pv,wv,nv] at convert
  have bits:view one 0 (NativeRational.wordWidth (NativeRationalOutputFile.precision B H))=
      BitStream.low (NativeRational.wordWidth (NativeRationalOutputFile.precision B H)) (residue B H I) []:=by
    dsimp only [one]
    rw [first]
    exact convert I (NativeRational.precision_lt _).le small input.2 input.1
  have core:=NativeRationalOutputFile.computed B H (residue B H I) one (ZMod.val_lt _).le bits
  have second_rows:second.rows v=NativeRationalOutputFile.routine.rows (NativeRationalOutputFile.params B H):=by
    rw [second,Family.Window.zero_rows,arguments_value]
  have ov:outputT.eval v=NativeRationalOutputFile.outputT.eval (NativeRationalOutputFile.params B H):=by
    rw [outputT,Family.Window.term_value,arguments_value]
  have lv:lengthT.eval v=NativeRationalOutputFile.sizeT.eval (NativeRationalOutputFile.params B H):=by
    rw [lengthT,Family.Window.term_value,arguments_value]
  rw [routine,Family.rows,rows_append,second_rows,ov,lv]
  exact core

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun N=>C*(N+1)^e) ∧
      ∀B H n:ℕ,∀I:ℤ,I.natAbs<2^n→
        Fields.bits (f (source B H n I))=
          NativeRationalRescale.result (NativeRational.wordWidth (NativeRationalOutputFile.precision B H)) H
            (NativeRationalOutputFile.selected B H (residue B H I)):=by
  obtain ⟨D,o,f,C,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) outputT lengthT
  exact ⟨D,o,f,C,e,run_,fun B H n I small=>(out (params B H n) _).trans (routine_value B H n I small)⟩

theorem source_length (B H n:ℕ) (I:ℤ):(source B H n I).1=8*(B+H+2*n+2):=by
  change (RawFamily.file (params B H n) (rawFile n I)).length*8=_
  simp only [RawFamily.file,RawFamily.header,params,rawFile,List.length_append,List.length_replicate,
    List.length_map,List.length_cons,List.length_reverse,List.length_nil,Nat.zero_add,
    BitStream.low_length,Nat.add_zero]
  change (B+H+n+(n+1)+1)*8=_
  ring

end Paper7.NativeRationalIntegerFile
#print axioms Paper7.NativeRationalIntegerFile.ordinary
#print axioms Paper7.NativeRationalIntegerFile.source_length
