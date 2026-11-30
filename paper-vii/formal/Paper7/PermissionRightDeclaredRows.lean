import Paper7.PermissionRightDeclaredNames
import Paper7.PermissionFixedRecordCycles
import Paper7.AlgebraPermissionRightPadSerializer

/-! The old clause prefix retains the measured rank of every occurring
name. One positive and one negative occurrence charge each declared
name, preserving every setting of every original free coordinate. -/
namespace Paper7.PermissionRightDeclaredRows
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedCompactRank PermissionExposedCompactOwner PermissionExposedInputFile PermissionExposedWriting
  PermissionExposedSourceLocation PermissionExposedWriteLoop PermissionExposedOriginalRow PermissionExposedOriginalRows
  PermissionExposedSubdivisionBytes WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter
open PermissionFixedPhaseBytes PermissionRecordChunks PermissionRecordChunkRows PermissionRightDeclaredNames
open scoped Classical
theorem original_rows (F:CNF (Fin n)) (w:ℕ):tape (row_ F 0 w) F.length=clauses w (rename (names F) F):=by
  rw [rows_eq];change _=(F.map _).flatMap _;rw [List.flatMap_map]
  apply PermissionRightOldRows.by_row;intro i
  rw [row_,dif_pos i.isLt]
  change _=List.replicate (F[i].map _).length true++[false]++literals w (F[i].map _)
  rw [List.length_map,lits_eq,List.flatMap_map]
  unfold singleRow;congr 1;apply PermissionRightOldRows.by_row;intro j
  let e:Position F:=⟨i,j⟩
  have who:which F (numbering F e)=((names F) (owner F e)).val:=by rw [which,Equiv.symm_apply_apply,names_at]
  unfold PermissionExposedOriginalRow.one;rw [dif_pos j.isLt];change literal_ w (last_ _ (which F (numbering F e)) _ 0) F[i][j].2=_
  rw [who];rfl
def chunk (w n:Term d):Chunk d:=.each n (PermissionFixedRecordCycles.rowBytes w)
  (clause w.up [(index,sign true),(index,sign false)])
theorem tail_ (w N:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (fits:N.eval v≤2^w.eval v):
    Spells m 0 (chunk w N) v (clauses (w.eval v) (tails (N.eval v))):=by
  let n:=N.eval v;let b:=w.eval v;let out:=fun j:ℕ=>PermissionFixedPhaseBytes.row b [(j,true),(j,false)]
  have eq:clauses b (tails n)=tape out n:=by
    rw [rows_eq,tape,PermissionExposedOrderedBytes.tape_eq]
    change (List.ofFn _).flatMap _=(List.ofFn (fun i:Fin n=>out i.val)).flatten
    rw [List.flatMap_def,List.map_ofFn];rfl
  rw [show clauses (w.eval v) (tails (N.eval v))=tape out n from eq]
  apply Spells.each
  · intro j hj;let z:=extend v j;have own:(index (k:=d)).eval z=j:=index_value ..
    have lifted:w.up.eval z=b:=Term.lifted w v j
    change Spells m 0 _ z (PermissionFixedPhaseBytes.row b [(j,true),(j,false)])
    rw [←lifted];apply written
    change List.Forall₂ _ [(index,sign true),(index,sign false)] [(j,true),(j,false)]
    have cap:j<2^w.up.eval z:=by rw [Term.lifted];exact hj.trans_le fits
    exact .cons ⟨own,cap,fixed ..⟩ (.cons ⟨own,cap,fixed ..⟩ .nil)
  · intro j _;rw [show (out j).length=1+2*(b+2) from PermissionFixedRecordCycles.row_length _ _]
    simp only [PermissionFixedRecordCycles.rowBytes,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl

theorem body (F:CNF (Fin n)) (w:ℕ):clauses w (target F)=clauses w (rename (names F) F)++clauses w (tails n):=by
  simp only [target,rows_eq,List.flatMap_append]
theorem length_ (F:CNF (Fin n)) (b:ℕ):(clauses b (rename (names F) F)).length=F.length+total F*(b+2):=by
  rw [←original_rows];simpa only [List.take_length] using prefix_length F 0 b F.length le_rfl
theorem tail_length (n b:ℕ):(clauses b (tails n)).length=n*(2*b+5):=by
  have widths:(tails n).map List.length=List.replicate n 2:=by simp [tails,List.map_ofFn,Function.comp_def]
  rw [clause_length];change (tails n).length+((tails n).map List.length).sum*(b+2)=_
  rw [widths,List.sum_replicate_nat];simp only [tails,List.length_ofFn];ring
#print axioms original_rows
#print axioms tail_
end Paper7.PermissionRightDeclaredRows

