import Paper7.AlgebraPermissionExposedFullRecords

/-! One fixed program prints every core clause into the standard
signed-CNF stream, before any singleton filling rows are appended. -/
set_option maxHeartbeats 800000
namespace Paper7.PermissionExposedCoreSerializer
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedLinkBlocks PermissionExposedWriteLoop
  PermissionExposedOriginalRows PermissionExposedTrimmedRecords PermissionExposedPathLetters PermissionExposedFullRecords
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Classical

def splitAt_ (dst m h w:Term d):=(dst.plus m).plus (h.times (w.plus (.constant 2)))
theorem split_eval (dst m h w:Term d) (v:Fin d→ℕ):
    (splitAt_ dst m h w).eval v=dst.eval v+m.eval v+h.eval v*(w.eval v+2):=by
  simp only [splitAt_,Term.plus,Term.times_value,Term.eval,Bin.eval]
def program (a:Layout d) (V H x y z w dst cap:Term d):Family d:=
  .seq (PermissionExposedOriginalRows.program a V H (lengthT x y z) w dst cap)
    (PermissionExposedLinkBlocks.program a V H x y z w (splitAt_ dst a.rows_ H w) cap)

theorem size_ {n:ℕ} (F:CNF (Fin n)) (x y z w:ℕ):
    (clauses w (formula F x y z)).length=F.length+total F*(w+2)+total F*(length x y z*(2*w+5)):=by
  rw [formula_clauses,List.length_append,prefix_length _ _ _ _ le_rfl,List.take_length]
  apply congrArg (fun t=>F.length+total F*(w+2)+t)
  exact PermissionExposedRecordScan.tlen _ (total F) _ (fun i _=>PermissionExposedRecordScan.tlen _ _ _ (fun j _=>block_length ..))

theorem printed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d)
    (V H x y z w dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m)
    (used:V.eval v=Fintype.card (Used F)) (occ:H.eval v=total F)
    (bits:V.eval v+(lengthT x y z).eval v*total F≤2^w.eval v) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+F.length+total F*(w.eval v+2)+total F*((lengthT x y z).eval v*(2*w.eval v+5))≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (clauses (w.eval v) (formula F (x.eval v) (y.eval v) (z.eval v))) m
      (rows 0 m ((program a V H x y z w dst cap).rows v)):=by
  let k:=lengthT x y z
  let body:=PermissionExposedOriginalRows.program a V H k w dst cap
  let mid:=rows 0 m (body.rows v);let after:=splitAt_ dst a.rows_ H w
  let old:=tape (row_ F (k.eval v) (w.eval v)) F.length
  have ol:old.length=F.length+total F*(w.eval v+2):=by rw [prefix_length _ _ _ _ le_rfl,List.take_length]
  have here:after.eval v=dst.eval v+old.length:=by rw [split_eval,h.rows_,occ,ol];omega
  have put:=PermissionExposedOriginalRows.printed F three a V H k w dst cap v m h used occ bits space (by omega)
  have oldW:Writes (cap.eval v) (dst.eval v) old m mid:=put
  have keep:=retained h (fun i hi=>oldW.2 i (by omega) (Or.inl (hi.trans_le space)))
  have links:=PermissionExposedLinkBlocks.all_bytes F three a V H x y z w after cap v mid keep used occ bits
    (by rw [here];omega) (by rw [here,ol,occ];omega)
  have match_:dst.eval v+old.length≤cap.eval v:=by rw [ol];omega
  rw [here,used,occ] at links
  rw [formula_clauses,←len_eval]
  apply PermissionExposedWriting.append _ _ old _ m mid _ match_ oldW
  simpa only [program,Family.rows,rows_append,body,mid,k,after] using links

#print axioms printed
end Paper7.PermissionExposedCoreSerializer
