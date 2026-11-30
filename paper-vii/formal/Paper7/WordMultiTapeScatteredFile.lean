import Paper7.WordMultiTapeScatteredMemory
import Paper7.WordMultiTapeOutputPairFiles

/-! Simulate the complete raw configuration once and emit the genuine
nonblank output symbols, flattened in their original track order. -/
namespace Paper7.WordSimulation.MultiTape.ScatteredFile
open CounterCode.Stmt.Emitter BooleanTree UniformTableau Interpreter Flat
open CircuitLanguages.Preparation

def addresses (q : ℕ) (n T : Term d) (out : Fin k):Fin B→Term d:=
  fun h=>ScatteredInput.resultCell q n T out h

def program (M : Machine q k B) (ctrl : Fin q→Bool)
    (fields : Fin k→Fin B→Option (ScatteredInput.Field (Term d))) (n T : Term d) (out : Fin k):Family d:=
  .seq (ScatteredInput.program M ctrl fields n T)
    (OutputPairs.family (addresses (B:=B) q n T out) (ScatteredInput.footprint q k B n T) (ResidueVerdict.next T))

def selection (q k B : ℕ) (n T : Term d):FamilyFile.Selection d:=
  OutputPairs.selection (B:=B) (ScatteredInput.footprint q k B n T) (ResidueVerdict.next T)

theorem file (M : Machine q k B) (ctrl : Fin q→Bool)
    (fields : Fin k→Fin B→Option (ScatteredInput.Field (Term d))) (n T : Term d) (out : Fin k)
    (v : Fin d→ℕ) (raw old : ℤ→Bool) (bits : ℕ→ℕ→Bool)
    (bound : ∀i h f,fields i h=some f→(f.values v).valid (n.eval v))
    (input_ : agree (n.eval v) old raw)
    (meaning : ∀j≤T.eval v,∀h : Fin B,
      (run M (ScatteredInput.state ctrl (ScatteredInput.evaluated fields v) raw) (T.eval v)).tape out j h=bits j h.val) :
    FamilyFile.result (program M ctrl fields n T out) (selection q k B n T) v old=
      (List.range (T.eval v+1)).flatMap (fun j=>if (List.finRange B).any (fun h=>bits j h.val)
        then (List.range B).map (bits j) else []):=by
  let mid:=rows 0 old ((ScatteredInput.program M ctrl fields n T).rows v)
  let U:=ScatteredInput.footprint q k B n T
  let a:=addresses (B:=B) q n T out
  have frame_:=ScatteredInput.frame M ctrl fields n T v bound raw old input_
  have cells:=OutputPairs.written a U (ResidueVerdict.next T) v mid bits
    (fun j hj h=>ScatteredInput.in_frame q n T v out h j (by change j<T.eval v+1 at hj;omega))
    (fun j hj h=>(frame_.2 out h j (by change j<T.eval v+1 at hj;omega)).trans (meaning j (by change j<T.eval v+1 at hj;omega) h))
  have emitted:=OutputPairs.selected_file U (ResidueVerdict.next T) v
    (rows 0 mid ((OutputPairs.family a U (ResidueVerdict.next T)).rows v)) bits cells.1
  simpa only [FamilyFile.result,program,Family.rows,rows_append,selection] using emitted

#print axioms file
end Paper7.WordSimulation.MultiTape.ScatteredFile
