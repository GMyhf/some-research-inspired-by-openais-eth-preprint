import Paper7.WordMultiTapeScatteredPairFile
import Paper7.WordMultiTapeRawFileSearch

/-! The ordinary binary input itself determines the source symbol
count. Its exact pair output includes the original source and RAM. -/
namespace Paper7.WordSimulation.MultiTape.RawPair
open CounterCode.Stmt.Emitter Interpreter
open CircuitLanguages.Preparation

def program (M : Machine q k B) (ctrl : Fin q→Bool) (source out : Fin k) (track : Fin B)
    (n T : Term d):Family d:=
  .each (ResidueVerdict.next n) (.branch n.up ((Term.constant B).times (ResidueSlices.index d))
    (ScatteredPairFile.program M ctrl (FlattenedInput.fields source (ResidueSlices.index d)) n.up T.up out track) .empty)

theorem selected_rows (M : Machine q k B) (ctrl : Fin q→Bool) (source out : Fin k) (track : Fin B)
    (n T : Term d) (v : Fin d→ℕ) (L : ℕ) (positive : 0<B) (length_ : n.eval v=B*L):
    (program M ctrl source out track n T).rows v=
      (ScatteredPairFile.program M ctrl (FlattenedInput.fields source (ResidueSlices.index d)) n.up T.up out track).rows
        (extend v L):=by
  have within:L<n.eval v+1:=by
    have le_:L≤B*L:=by simpa only [one_mul] using Nat.mul_le_mul_right L (show 1≤B by omega)
    omega
  have condition (i : ℕ):n.up.eval (extend v i)=((Term.constant B).times (ResidueSlices.index d)).eval (extend v i)↔i=L:=by
    simp only [Term.lifted,Term.times_value,Term.eval,ResidueSlices.index,extend,Fin.lastCases_last,length_]
    constructor
    · intro eq;exact (Nat.mul_left_cancel positive eq).symm
    · rintro rfl;rfl
  change (List.range (n.eval v+1)).flatMap (fun i=>
    if n.up.eval (extend v i)=((Term.constant B).times (ResidueSlices.index d)).eval (extend v i)
    then (ScatteredPairFile.program M ctrl (FlattenedInput.fields source (ResidueSlices.index d)) n.up T.up out track).rows (extend v i)
    else [])=_
  simp_rw [condition]
  exact range_only _ _ L within

theorem selection_lift (q k B : ℕ) (n T : Term d) (v : Fin d→ℕ) (j : ℕ):
    (ScatteredPairFile.selection q k B n.up T.up).pairs (extend v j)=
      (ScatteredPairFile.selection q k B n T).pairs v:=by
  simp only [ScatteredPairFile.selection,PairOutput.pairs,RawFile.footprint_lift,
    ResidueVerdict.next,Term.plus,Term.eval,Bin.eval,Term.lifted]

#print axioms selected_rows
end Paper7.WordSimulation.MultiTape.RawPair
