import Paper7.CircuitBlocksD2DegreeMaximum

noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeGraphCounter NativePhysicalSlots.Stream NativePhysicalSlots.File NativeDfsNetwork.BareGraph NativeBinary
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
def selector:Plan 7:=select_ (exactDegree firstTable.up E.up keys.up index) (many index true)
theorem measured_degree:Prints real (fun g=>tally (degree g)):=by
  obtain ⟨D,o,f,A,e,clock,printed⟩:=physical (by decide:7≤252) sweepAll selector U endTable
  apply (copy real).raw clock;intro g
  let v:=dims g;let z:=rows 0 (boot g) (sweepAll.rows v)
  obtain ⟨ef,vf,hf,_,_,ub⟩:=measures g
  have num:keys.eval v=g.V+g.H:=by change V.eval v+H.eval v=_;rw [vf,hf]
  have small:degree g<U.eval v:=by
    rw [ub];have le:degree g≤max 1 g.E:=(room g).2;unfold NativeGraphMeasure.sum_;omega
  have valid:=swept g
  have candidate (j:ℕ) (_:j<U.eval v):(exactDegree firstTable.up E.up keys.up index).holds (extend v j) z (endTable.eval v) ↔ j=degree g:=by
    have same:((block firstTable.up E.up keys.up).eval (extend v j))=endTable.eval v:=by
      rw [at_block,Term.lifted,Term.lifted,Term.lifted];exact (at_block firstTable E keys v).symm
    rw [←same];apply (unique firstTable.up E.up keys.up index (extend v j) z g
      (by simpa only [Term.lifted] using ef) (by simpa only [Term.lifted] using num)
      (by simpa only [Term.lifted] using valid)).trans;rw [index_value]
  have point:=printed v g.raw ((Nat.zero_le _).trans_lt small)
  apply point.trans
  change text_ (U.eval v) z (endTable.eval v) (select_ _ _) v=_
  rw [selected_ _ _ _ _ _ (degree g) v small candidate,many_ _ true _ _ _ _ (by rw [index_value];exact small.le),index_value]
  rfl
theorem degree_file:Prints naked (fun g=>tally (degree g)):=measure.then_ measured_degree

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.degree_file
