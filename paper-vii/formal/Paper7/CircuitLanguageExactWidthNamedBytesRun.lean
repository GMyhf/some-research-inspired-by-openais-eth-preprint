import Paper7.CircuitLanguageExactWidthNamedStencil

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open Relativized NativeBoolean WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactOutput CompactMemory QuerySegments Cuboid
open ReductionLanguages CircuitEncoding.Code

theorem printed_bytes (D : Description) (N : Term k) (v : Fin k→ℕ) (sz:N.eval v=fileLength D) (valid:Valid (base D.inputs) D.body):
    FamilyFile.result (family N) (output N) v (raw D)=write (expanded D):=by
  let m:=state D N v
  let B:=width D.inputs (fileLength D+base D.inputs)
  let xs:=parts D B
  let R:=(rowCap N).eval v
  let C:=(colCap N).eval v
  have h:=ready D N v
  have w:=source_bound D
  have wh:=Nat.log2_le_self (D.inputs+(fileLength D+base D.inputs)+2)
  rw [expanded_file D valid,←parts_flat D]
  change FamilyFile.result (.seq (CompactMemory.program (capacity N)) _) _ v (raw D)=xs.flatten
  rw [output,PairGrid.file]
  change (List.range R).flatMap (fun r=>(List.range C).filterMap (fun j=>if (stencil N).value (env v r j 0) m then some ((stencil N).value (env v r j 1) m) else none))=_
  have eq (r : ℕ):(List.range C).filterMap (fun j=>if (stencil N).value (env v r j 0) m then some ((stencil N).value (env v r j 1) m) else none)=
      (List.range C).filterMap (fun j=>(xs[r]?).bind (fun row=>row[j]?)):=congrArg ((List.range C).filterMap ·) (funext (one_cell D N v m sz h r))
  simp only [eq]
  apply WitnessRows.collect
  · dsimp only [R,rowCap];rw [Term.times_value]
    change (parts D B).length≤(N.eval v+2)*60
    simp only [parts,List.length_append,List.length_singleton,List.length_map,List.length_reverse,List.length_range,sz];unfold base;omega
  · intro row inside;have le:=row_lengths D B row inside
    dsimp only [C,colCap];rw [Term.times_value]
    change row.length≤(N.eval v+2)*700;rw [sz];unfold B CircuitEncoding.Code.width base at *;omega


end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.printed_bytes

