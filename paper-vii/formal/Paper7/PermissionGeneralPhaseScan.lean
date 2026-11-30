import Paper7.PermissionGeneralPhaseRowExecution
import Paper7.AlgebraPermissionExposedRowScanner

/-! Dispatch on the actual cursor and terminated unary clause width
before emitting the chronologically phased clause. -/
namespace Paper7.PermissionGeneralPhaseScan
open DefinitionalCNF PermissionDiagonalOrder PermissionExposedSourceLocation PermissionExposedWriting
open PermissionExposedInputFile PermissionExposedRowLocation PermissionExposedParameterScan
open PermissionExposedRowScanner (target target_eval)
open PermissionExposedWriteLoop
open PermissionExposedLinkBlocks (idx idx_eval)
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree CircuitLanguages.Preparation ResidueVerdict
def withArity (a:Layout d) (H e c w dst cap:Term d):Family d:=
  let s:=first a.ptr c e
  code (PermissionGeneralPhaseRowExecution.program a.up H.up e.up (idx d) s.up w.up dst.up cap.up) (.constant 4) cap
    (fun flag=>arity a.ptr.up a.bytes_.up c.up s.up (idx d) flag)

theorem at_prefix {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d)
    (H e c w dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (r:Fin F.length)
    (mass:H.eval v=total F) (prefix_:e.eval v=total (F.take r.val)) (row_:c.eval v=r.val)
    (bits:n*(total F+1)≤2^w.eval v) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+1+F[r].length*(w.eval v+2)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (PermissionFixedPhaseBytes.row (w.eval v) (PermissionGeneralPhaseRow.signedRow F r)) m
      (rows 0 m ((withArity a H e c w dst cap).rows v)):=by
  let s:=first a.ptr c e;let pos:=F[r].length
  let body:=PermissionGeneralPhaseRowExecution.program a.up H.up e.up (idx d) s.up w.up dst.up cap.up
  have sl:s.eval v=start F r.val:=by rw [first_eval,h.ptr,row_,prefix_,PermissionExposedSourceOrdinal.offset F r.val r.isLt.le]
  have one:pos<4:=Nat.lt_succ_of_le (three _ (List.getElem_mem r.isLt))
  apply PermissionExposedRecordScan.writes body (.constant 4) cap _ v m (a.end_.eval v) pos _ _ one space
    (by rw [PermissionGeneralPhaseRowExecution.row_length];omega)
  · intro j hj
    let z:=extend v j;let f:=flag body (.constant 4) cap
    have lv (t:Term d):t.up.eval z=t.eval v:=Term.lifted ..
    have fl:cap.eval v<f.eval v:=NativeFieldChoice.live_bound body (.constant 4) cap v
    have pre:=PermissionExposedSourceLocation.lift h j
    have result_:=arity_test F a.up c.up s.up (idx d) f.up z m pre r ((lv _).trans row_) ((lv _).trans sl)
      (by rw [idx_eval];exact hj) (by change a.end_.up.eval z≤_;rw [lv,lv];omega)
    have posEq:(idx d).eval z=j:=idx_eval ..
    simpa only [Layout.up,lv,posEq] using result_
  · let z:=extend v pos
    have lv (t:Term d):t.up.eval z=t.eval v:=Term.lifted ..
    have pre:=PermissionExposedSourceLocation.lift h pos
    have result_:=PermissionGeneralPhaseRowExecution.printed F a.up H.up e.up (idx d) s.up w.up dst.up cap.up z m pre r
      ((lv _).trans mass) ((lv _).trans prefix_) (idx_eval ..) ((lv _).trans sl)
      (by rw [lv];exact bits) (by change a.end_.up.eval z≤_;rw [lv,lv];exact space)
      (by rw [lv,idx_eval,lv,lv];exact room)
    simpa only [lv] using result_

def program (a:Layout d) (H c w dst cap:Term d):Family d:=
  code (withArity a.up H.up (idx d) c.up w.up (target dst.up c.up (idx d) w.up) cap.up) (next H) cap
    (fun flag=>(prefixFlag a.ptr.up a.bytes_.up c.up (idx d)).source flag)

theorem row_bytes {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d)
    (H c w dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (r:Fin F.length)
    (occ:H.eval v=total F) (row_:c.eval v=r.val)
    (bits:n*(total F+1)≤2^w.eval v) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+r.val+total (F.take r.val)*(w.eval v+2)+1+F[r].length*(w.eval v+2)≤cap.eval v):
    let p:=dst.eval v+r.val+total (F.take r.val)*(w.eval v+2)
    Writes (cap.eval v) p (PermissionFixedPhaseBytes.row (w.eval v) (PermissionGeneralPhaseRow.signedRow F r)) m (rows 0 m ((program a H c w dst cap).rows v)):=by
  dsimp only
  let p:=total (F.take r.val);let dest:=target dst.up c.up (idx d) w.up
  let body:=withArity a.up H.up (idx d) c.up w.up dest cap.up
  have seen:=take_le F r.val
  apply PermissionExposedRecordScan.writes body (next H) cap _ v m (a.end_.eval v) p _ _
    (by change p<H.eval v+1;dsimp only [p];omega) (by omega) (by rw [PermissionGeneralPhaseRowExecution.row_length];omega)
  · intro j hj
    let z:=extend v j;let f:=flag body (next H) cap
    have lv (t:Term d):t.up.eval z=t.eval v:=Term.lifted ..
    have fl:cap.eval v<f.eval v:=NativeFieldChoice.live_bound body (next H) cap v
    have pre:=PermissionExposedSourceLocation.lift h j
    have check:=prefix_truth F a.up c.up (idx d) z m pre r ((lv _).trans row_)
    have result_:=checked _ f.up _ z m check (by change a.end_.up.eval z≤_;rw [lv,lv];omega)
    have posEq:(idx d).eval z=j:=idx_eval ..
    simpa only [Layout.up,lv,posEq] using result_
  · let z:=extend v p
    have lv (t:Term d):t.up.eval z=t.eval v:=Term.lifted ..
    have pre:=PermissionExposedSourceLocation.lift h p
    have where_ : dest.eval z = dst.eval v+r.val+p*(w.eval v+2) :=
      (target_eval dst.up c.up (idx d) w.up z).trans (by rw [lv,lv,show (idx d).eval z=p from idx_eval ..,lv,row_])
    have result_:=at_prefix F three a.up H.up (idx d) c.up w.up dest cap.up z m pre r
      ((lv _).trans occ) (idx_eval ..) ((lv _).trans row_)
      (by rw [lv];exact bits) (by change a.end_.up.eval z≤_;rw [lv,where_];omega)
      (by rw [where_,lv,lv];exact room)
    simpa only [lv,where_] using result_

#print axioms row_bytes
end Paper7.PermissionGeneralPhaseScan
