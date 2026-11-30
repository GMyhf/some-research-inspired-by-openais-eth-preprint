import Paper7.WordMultiTapePairOutput
import Paper7.WordMultiTapeScatteredMemory

/-! One complete machine tableau is followed by a real file schema
containing the unchanged original bits and the complete chosen RAM
window, in the project's ordinary self-delimiting pair format. -/
namespace Paper7.WordSimulation.MultiTape.ScatteredPairFile
open CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def program (M : Machine q k B) (ctrl : Fin q→Bool)
    (fields : Fin k→Fin B→Option (ScatteredInput.Field (Term d))) (n T : Term d)
    (out : Fin k) (track : Fin B):Family d:=
  .seq (ScatteredInput.program M ctrl fields n T)
    (PairOutput.program n (ResidueVerdict.next T) (.constant 0)
      (ScatteredInput.resultCell q n T out track) (ScatteredInput.footprint q k B n T))

def selection (q k B : ℕ) (n T : Term d):FamilyFile.Selection d:=
  PairOutput.selection n (ResidueVerdict.next T) (ScatteredInput.footprint q k B n T)

def result (n T : ℕ) (raw data : ℤ→Bool):Input:=
  pair ⟨n,fun i=>raw i.val⟩ (fun i : Fin (T+1)=>data i.val)

theorem file (M : Machine q k B) (ctrl : Fin q→Bool)
    (fields : Fin k→Fin B→Option (ScatteredInput.Field (Term d))) (n T : Term d)
    (out : Fin k) (track : Fin B) (v : Fin d→ℕ) (raw old : ℤ→Bool)
    (bounded : ∀i h f,fields i h=some f→(f.values v).valid (n.eval v))
    (source : agree (n.eval v) old raw):
    FamilyFile.result (program M ctrl fields n T out track) (selection q k B n T) v old=
      Fields.bits (result (n.eval v) (T.eval v) raw
        (fun z=>(run M (ScatteredInput.state ctrl (ScatteredInput.evaluated fields v) raw)
          (T.eval v)).tape out z track)):=by
  let mid:=rows 0 old ((ScatteredInput.program M ctrl fields n T).rows v)
  let U:=ScatteredInput.footprint q k B n T
  let a:=ScatteredInput.resultCell q n T out track
  obtain ⟨keptInput,cells⟩:=ScatteredInput.frame M ctrl fields n T v bounded raw old source
  have left_:(Term.constant 0).eval v+n.eval v≤U.eval v:=by
    simpa only [Term.eval,Nat.zero_add] using ScatteredInput.after_prefix q k B n T v
  have right_:a.eval v+(ResidueVerdict.next T).eval v≤U.eval v:=by
    have h:=ScatteredInput.in_frame q n T v out track (T.eval v) le_rfl
    change a.eval v+T.eval v<U.eval v at h
    change a.eval v+(T.eval v+1)≤U.eval v
    omega
  have emitted:=PairOutput.file n (ResidueVerdict.next T) (.constant 0) a U v mid left_ right_
  have inputBits:ResidueSlices.rawBits mid 0 (n.eval v)=fun i=>raw i.val:=by
    funext i
    simpa only [ResidueSlices.rawBits,Nat.zero_add] using (keptInput i.val i.isLt).trans (source i.val i.isLt)
  have outputBits:ResidueSlices.rawBits mid (a.eval v) (T.eval v+1)=
      fun i : Fin (T.eval v+1)=>(run M (ScatteredInput.state ctrl (ScatteredInput.evaluated fields v) raw)
        (T.eval v)).tape out i.val track:=by
    funext i
    exact cells out track i.val (by have:=i.isLt;omega)
  simp only [ResidueVerdict.next,Term.plus,Term.eval,Bin.eval] at emitted
  rw [inputBits,outputBits] at emitted
  simpa only [FamilyFile.result,program,Family.rows,rows_append,selection,mid,result] using emitted

#print axioms file
end Paper7.WordSimulation.MultiTape.ScatteredPairFile
