import Paper7.NativePhysicalStreamFile
import Paper7.CircuitLanguageFamilyFileTransducer
import Paper7.QuadraticVerifierPhysicalGateCapture

namespace Paper7.CircuitBlocks.Boundary.Emit
open NativeBinary NativePhysicalSlots.Stream PermissionExposedPairStream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Relativized CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.GateQueries

theorem result_plan (F:Family k) (p:Plan k) (U A:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (positive:0<U.eval v):
    FamilyFile.result (.seq F (writer p U A)) (selectionAt (width U p) A) v m=text_ (U.eval v) (rows 0 m (F.rows v)) (A.eval v) p v:=by
  let mm:=rows 0 m (F.rows v);let ps:=pairs p (U.eval v) mm (A.eval v) v
  have cells_:ps.length=(width U p).eval v:=by simp only [ps,pairs,List.length_map,List.length_range,width_]
  have positions:(selectionAt (width U p) A).pairs v=sites (A.eval v) ps.length:=by
    rw [cells_];unfold FamilyFile.Selection.pairs sites
    apply List.map_congr_left;intro i _
    simp only [selectionAt,PairGrid.cell,Term.plus,Term.times_value,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last,Nat.add_zero,Nat.mul_comm i 2]
  have file_:=written p U A v mm positive
  simp only [FamilyFile.result,Family.rows,rows_append,positions]
  exact (PermissionExposedPairStream.printed _ _ ps file_).trans (chosen p _ mm _ v positive)

theorem plain_plan (F:Family 1) (p:Plan 1) (U A:Term 1):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀x:Input,let v:=fun _:Fin 1=>x.1
      0<U.eval v→Fields.bits (f x)=text_ (U.eval v) (rows 0 (memory (Fields.bits x)) (F.rows v)) (A.eval v) p v:=by
  let G:=Family.seq F (writer p U A);let s:=selectionAt (width U p) A
  obtain ⟨C,e,cost⟩:=FamilyFile.files G s
  refine ⟨FamilyFile.transducer G s,FamilyFile.output G s,fun x=>Fields.word (FamilyFile.original G s x),C,e,cost,?_⟩
  intro x;dsimp only;intro pos
  rw [Fields.bits_word];exact result_plan F p U A _ _ pos

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.plain_plan

