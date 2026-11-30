import Paper7.NativeRationalFile
import Paper7.NativeRationalRescale
import Paper7.NativeFamilyReparam

set_option maxHeartbeats 1600000

namespace Paper7.NativeRationalOutputFile
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def precision (B H:ℕ):ℕ:=2*(B+H)+3
def params (B H:ℕ):Fin 2→ℕ:=![B,H]
def heightT:Term 2:=(.var 0:Term 2).plus (.var 1)
def precisionT:Term 2:=((.constant 2:Term 2).times heightT).plus (.constant 3)
def arguments:Fin 2→Term 2:=![precisionT,heightT]
def widthT:Term 2:=Family.Window.term arguments NativeRationalOriginalState.widthT
def rawT:Term 2:=Family.Window.term arguments NativeRationalOriginalState.outputT
def outputT:Term 2:=rawT.plus ((.constant 2:Term 2).times widthT)
def sizeT:Term 2:=widthT.plus ((.var 1:Term 2).plus widthT)
@[irreducible] def first:Family 2:=Family.Window.place NativeRationalOriginalState.routine arguments (.constant 0)
@[irreducible] def routine:Family 2:=.seq first (NativeRationalRescale.program widthT (.var 1) rawT outputT)
def source (B H R:ℕ):Input:=RawFamily.binarySource (by decide:2≤252) (params B H)
  (NativeRationalOriginalState.rawFile (precision B H) R)
def selected (B H R:ℕ):ℤ×ℕ:=NativeRational.select (2^(B+H)) (NativeRational.candidate R (2^precision B H))
  (NativeRational.candidateCount (precision B H))

theorem arguments_value (B H:ℕ):Family.Window.args arguments (params B H)=
    NativeRationalOriginalState.params (precision B H) (B+H):=by
  funext i
  fin_cases i <;> rfl

theorem width_value (B H:ℕ):widthT.eval (params B H)=NativeRational.wordWidth (precision B H):=by
  rw [widthT,Family.Window.term_value,arguments_value,NativeRationalOriginalState.width_value]

theorem routine_value (B H R:ℕ) (small:R≤2^precision B H):
    view (rows 0 (memory (NativeRationalOriginalState.rawFile (precision B H) R)) (routine.rows (params B H)))
      (outputT.eval (params B H)) (sizeT.eval (params B H))=
      NativeRationalRescale.result (NativeRational.wordWidth (precision B H)) H (selected B H R):=by
  let v:=params B H
  let m:=memory (NativeRationalOriginalState.rawFile (precision B H) R)
  let one:=rows 0 m (first.rows v)
  have wv:widthT.eval v=NativeRational.wordWidth (precision B H):=width_value B H
  have fv:first.rows v=NativeRationalOriginalState.routine.rows (NativeRationalOriginalState.params (precision B H) (B+H)):=by
    rw [first,Family.Window.zero_rows,arguments_value]
  have rv:rawT.eval v=NativeRationalOriginalState.outputT.eval (NativeRationalOriginalState.params (precision B H) (B+H)):=by
    rw [rawT,Family.Window.term_value,arguments_value]
  have pair:view one (rawT.eval v) (2*widthT.eval v)=NativeRational.pairBits (widthT.eval v) (selected B H R):=by
    rw [wv,rv]
    dsimp only [one]
    rw [fv]
    have h:=NativeRationalOriginalState.routine_value (precision B H) (B+H) R small (by unfold precision;omega)
    simpa only [NativeRationalOriginalState.sizeT,Term.times_value,Term.eval,NativeRationalOriginalState.width_value] using h
  have correct:=NativeRationalRescale.computed widthT (.var 1:Term 2) rawT outputT v one (selected B H R)
    (by simp only [outputT,Term.plus,Term.eval,Bin.eval,Term.times_value];exact le_rfl) pair
  have hv:(Term.var (1:Fin 2)).eval v=H:=rfl
  have sv:sizeT.eval v=widthT.eval v+(H+widthT.eval v):=rfl
  rw [wv,hv] at correct
  rw [routine,Family.rows,rows_append,sv,wv]
  exact correct.2

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun N=>C*(N+1)^e) ∧
      ∀B H R:ℕ,R≤2^precision B H →
        Fields.bits (f (source B H R))=
          NativeRationalRescale.result (NativeRational.wordWidth (precision B H)) H (selected B H R):=by
  obtain ⟨D,o,f,C,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) outputT sizeT
  exact ⟨D,o,f,C,e,run_,fun B H R small=>(out (params B H) _).trans (routine_value B H R small)⟩

theorem original_value (B H R:ℕ) (a:ℤ) (b:ℕ)
    (valid:NativeRational.Valid (2^(B+H)) (2^precision B H) R a b):
    0<(selected B H R).2*2^H ∧
      ((selected B H R).1:ℚ)/((selected B H R).2*2^H:ℕ)=((a:ℚ)/b)/(2^H:ℕ):=by
  have exact_:=NativeRational.selected _ _ _ _ (NativeRational.original_precision B H) le_rfl a b valid
  change NativeRational.Valid (2^(B+H)) (2^precision B H) R (selected B H R).1 (selected B H R).2 ∧
    ((selected B H R).1:ℚ)/(selected B H R).2=(a:ℚ)/b at exact_
  refine ⟨Nat.mul_pos exact_.1.2.1 (Nat.two_pow_pos H),?_⟩
  rw [NativeRationalRescale.value,exact_.2]

theorem source_length (B H R:ℕ):
    (source B H R).1=8*(B+H+NativeRational.wordWidth (precision B H)+1):=by
  change (RawFamily.file (params B H) (NativeRationalOriginalState.rawFile (precision B H) R)).length*8=_
  simp only [RawFamily.file,RawFamily.header,params,NativeRationalOriginalState.rawFile,List.length_append,
    List.length_replicate,List.length_map,List.length_nil,List.length_singleton,Nat.zero_add,BitStream.low_length,Nat.add_zero]
  change (B+H+NativeRational.wordWidth (precision B H)+1)*8=_
  ring

end Paper7.NativeRationalOutputFile
#print axioms Paper7.NativeRationalOutputFile.ordinary
#print axioms Paper7.NativeRationalOutputFile.original_value
