import Paper7.PermissionGeneralPhaseLiteral

/-! One chosen source clause retains its width and signs. Its fields
are read from the source row and relabelled in chronological order. -/
namespace Paper7.PermissionGeneralPhaseRow
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedInputFile
open PermissionExposedSourceLocation PermissionRecordChunks PermissionRecordChunkRows PermissionExposedWriting
open PermissionGeneralPhaseLiteral PermissionExposedWriteLoop PermissionFixedPhaseBytes
open CircuitEncoding.Code NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter
def item (B N H E W a r:Term d):Chunk (d+1):=piece B.up N.up H.up (E.up.plus index) W.up
  (PermissionExposedOriginalRow.address a.up r.up index B.up)
def single (B N H E W a r:Term d):Chunk d:=
  .seq (unary r) (.each r (succ_ W) (item B N H E W a r))
def actualName (F:CNF (Fin n)) (r:Fin F.length) (j:Fin F[r].length):ℕ:=
  F[r][j].1.val*(total F+1)+(numbering F ⟨r,j⟩).val+1
def signedRow (F:CNF (Fin n)) (r:Fin F.length):Clause ℕ:=List.ofFn (fun j:Fin F[r].length=>(actualName F r j,F[r][j].2))
theorem actual (F:CNF (Fin n)) (c:Fin F.length) (a:Layout d) (H E W src R:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (pre:Ready F a v m) (mass:H.eval v=total F)
    (before:E.eval v=total (F.take c.val)) (loc:src.eval v=start F c.val) (arity:R.eval v=F[c].length)
    (fit:n*(total F+1)≤2^W.eval v):
    Spells m (a.end_.eval v) (single a.ptr a.vars H E W src R) v (row (W.eval v) (signedRow F c)):=by
  let b:=W.eval v;let f:ℕ→List Bool:=fun j=>if h:j<F[c].length then
    F[c][j].2::field b (actualName F c ⟨j,h⟩) else []
  have body:(signedRow F c).flatMap (fun p=>p.2::field b p.1)=tape f (R.eval v):=by
    rw [arity,tape,PermissionExposedOrderedBytes.tape_eq, signedRow,List.flatMap_def,List.map_ofFn]
    apply congrArg List.flatten;apply congrArg List.ofFn;funext i
    simp only [f,dif_pos i.isLt,Function.comp_apply];rfl
  have head_:Spells m (a.end_.eval v) (unary R) v (List.replicate (signedRow F c).length true++[false]):=by
    rw [show (signedRow F c).length=R.eval v by rw [arity,signedRow,List.length_ofFn]];exact unary_ .. 
  change Spells _ _ _ _ (_++(signedRow F c).flatMap (fun p=>p.2::field b p.1));rw [body]
  apply Spells.seq head_;apply Spells.each
  · intro j hj
    let z:=extend v j;let p:Fin F[c].length:=⟨j,hj.trans_eq arity⟩
    have lv (t:Term d):t.up.eval z=t.eval v:=Term.lifted ..
    have ord:(E.up.plus index).eval z=(numbering F ⟨c,p⟩).val:=by
      rw [PermissionExposedSourceOrdinal.position];change E.up.eval z+index.eval z=_;rw [lv,index_value,before]
    have asrc:(PermissionExposedOriginalRow.address src.up R.up index a.ptr.up).eval z=pos F c j:=by
      rw [PermissionExposedOriginalRow.address_,lv,lv,index_value,lv,loc,arity,pre.ptr];rfl
    have got:=PermissionGeneralPhaseLiteral.actual F c p a.up H.up (E.up.plus index) W.up
      (PermissionExposedOriginalRow.address src.up R.up index a.ptr.up) z m (lift pre j)
      ((lv _).trans mass) ord asrc (by rw [lv];exact fit)
    rw [show a.up.end_.eval z=a.end_.eval v from lv _,lv W] at got
    change Spells _ _ _ _ (if h:j<F[c].length then _ else _);rw [dif_pos p.isLt];exact got
  · intro j hj;have l:j<F[c].length:=hj.trans_eq arity
    change (f j).length=(succ_ W).eval v
    simp only [f,dif_pos l,List.length_cons,field_length];rfl
#print axioms actual
end Paper7.PermissionGeneralPhaseRow

