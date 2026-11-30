import Paper7.WordMultiTapeScatteredFile
import Paper7.WordMultiTapeFlattenedInput
import Paper7.WordMultiTapeUniqueLoop

/-! The source-symbol count is measured inside a deterministic bounded
loop from the standard binary input length. No unary-size advice is supplied. -/
namespace Paper7.WordSimulation.MultiTape.RawFile
open CounterCode.Stmt.Emitter BooleanTree UniformTableau Interpreter
open CircuitLanguages.Preparation

def program (M : Machine q k B) (ctrl : Fin q→Bool) (source out : Fin k) (n T : Term d):Family d:=
  .each (ResidueVerdict.next n) (.branch n.up ((Term.constant B).times (ResidueSlices.index d))
    (ScatteredFile.program M ctrl (FlattenedInput.fields source (ResidueSlices.index d)) n.up T.up out) .empty)

theorem selected_rows (M : Machine q k B) (ctrl : Fin q→Bool) (source out : Fin k) (n T : Term d)
    (v : Fin d→ℕ) (L : ℕ) (positive : 0<B) (length_ : n.eval v=B*L) :
    (program M ctrl source out n T).rows v=
      (ScatteredFile.program M ctrl (FlattenedInput.fields source (ResidueSlices.index d)) n.up T.up out).rows (extend v L):=by
  have within : L<n.eval v+1:=by
    have le_:L≤B*L:=by simpa only [one_mul] using Nat.mul_le_mul_right L (show 1≤B by omega)
    omega
  have condition (i : ℕ) : n.up.eval (extend v i)=((Term.constant B).times (ResidueSlices.index d)).eval (extend v i) ↔ i=L:=by
    simp only [Term.lifted,Term.times_value,Term.eval,ResidueSlices.index,extend,Fin.lastCases_last,length_]
    constructor
    · intro eq;exact (Nat.mul_left_cancel positive eq).symm
    · rintro rfl;rfl
  change (List.range (n.eval v+1)).flatMap (fun i=>
    if n.up.eval (extend v i)=((Term.constant B).times (ResidueSlices.index d)).eval (extend v i)
    then (ScatteredFile.program M ctrl (FlattenedInput.fields source (ResidueSlices.index d)) n.up T.up out).rows (extend v i) else [])=_
  simp_rw [condition]
  exact range_only _ _ L within

theorem footprint_lift (q k B : ℕ) (n T : Term d) (v : Fin d→ℕ) (j : ℕ) :
    (ScatteredInput.footprint q k B n.up T.up).eval (extend v j)=(ScatteredInput.footprint q k B n T).eval v:=by
  simp only [ScatteredInput.footprint,GeneralTableau.scratch,Term.plus,Term.eval,Bin.eval,
    base_value,cell_count,Term.lifted,window_value]

theorem selection_lift (q k B : ℕ) (n T : Term d) (v : Fin d→ℕ) (j : ℕ) :
    (ScatteredFile.selection q k B n.up T.up).pairs (extend v j)=(ScatteredFile.selection q k B n T).pairs v:=by
  simp only [ScatteredFile.selection,OutputPairs.pairs,footprint_lift,ResidueVerdict.next,
    Term.plus,Term.eval,Bin.eval,Term.lifted]

#print axioms selected_rows
end Paper7.WordSimulation.MultiTape.RawFile
