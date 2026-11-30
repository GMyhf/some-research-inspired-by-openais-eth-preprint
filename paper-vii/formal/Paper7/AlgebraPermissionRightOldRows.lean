import Paper7.AlgebraPermissionExposedOriginalRows
import Paper7.AlgebraPermissionExposedOrderedBytes

/-! Widen the actual signed original file to the target pointer width.
When every declared variable occurs, the verified occurrence-rank
reader returns precisely that original variable number. -/
namespace Paper7.PermissionRightOldRows
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedCompactRank PermissionExposedCompactOwner PermissionExposedInputFile PermissionExposedWriting
  PermissionExposedSourceLocation PermissionExposedWriteLoop PermissionExposedOriginalRow PermissionExposedOriginalRows
  PermissionExposedSubdivisionBytes WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open scoped Classical
variable {n:ℕ} (F:CNF (Fin n)) (used:Function.Surjective (owner F))
include used in
theorem active_rank (i:ℕ) (within:i≤n):rank (live F) i=i:=by
  induction i with
  | zero=>rfl
  | succ j ih=>
    rw [PermissionExposedCompactRank.step,ih (by omega),(yes F ⟨j,by omega⟩).mpr (used _)];rfl
include used in
theorem count_:Fintype.card (Used F)=n:=(size F).symm.trans (active_rank F used _ le_rfl)

theorem by_row {X:Type} (l:List X) (f:ℕ→List Bool) (g:X→List Bool) (same:∀i:Fin l.length,f i.val=g l[i]):
    tape f l.length=l.flatMap g:=by
  rw [tape,PermissionExposedOrderedBytes.tape_eq,List.flatMap_def]
  apply congrArg List.flatten;apply List.ext_getElem
  · simp
  · intro i a _;simp only [List.length_ofFn] at a;simpa using same ⟨i,a⟩
include used in
theorem old (w:ℕ):tape (row_ F 0 w) F.length=clauses w F:=by
  rw [rows_eq];apply by_row;intro i
  rw [row_,dif_pos i.isLt]
  change _=List.replicate F[i].length true++[false]++literals w F[i]
  unfold singleRow;rw [lits_eq];congr 1
  apply by_row;intro j
  let e:Position F:=⟨i,j⟩
  have which_:which F (numbering F e)=(owner F e).val:=by rw [which,Equiv.symm_apply_apply,active_rank F used _ (owner F e).isLt.le]
  unfold PermissionExposedOriginalRow.one;rw [dif_pos j.isLt];change literal_ w (last_ _ (which F (numbering F e)) _ 0) F[i][j].2=_
  rw [which_];rfl

include used in
theorem printed (three:∀c∈F,c.length≤3) (a:Layout d) (V H w dst cap:Term d) (v:Fin d→ℕ)
    (m:ℤ→Bool) (ready:Ready F a v m) (n_:V.eval v=n) (h:H.eval v=total F)
    (bits:n≤2^w.eval v) (space:a.end_.eval v≤dst.eval v) (room:dst.eval v+F.length+total F*(w.eval v+2)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (clauses (w.eval v) F) m
      (rows 0 m ((PermissionExposedOriginalRows.program a V H (.constant 0) w dst cap).rows v)):=by
  have raw:=PermissionExposedOriginalRows.printed F three a V H (.constant 0) w dst cap v m ready
    (n_.trans (count_ F used).symm) h (by change V.eval v+0*total F≤_;simpa only [n_,zero_mul,Nat.add_zero] using bits) space room
  rw [←old F used];exact raw

#print axioms printed
end Paper7.PermissionRightOldRows
