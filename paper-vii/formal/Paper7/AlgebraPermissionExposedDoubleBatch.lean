import Paper7.AlgebraPermissionExposedDoubleAt

/-! A single fixed row program puts both true per-point files into each
successive slot of the original chronological grid. -/
namespace Paper7.PermissionExposedDoubleBatch
open DefinitionalCNF PermissionDiagonalOrder PermissionExposedSourceLocation PermissionExposedWriting
  PermissionExposedLinkBlocks PermissionExposedWriteLoop PermissionTransferTables PermissionTransferGeneratedTables
  PermissionExposedDoubleFrame PermissionExposedDoubleAt
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open scoped Classical

noncomputable def batch {q:ℕ} (F:CNF (Fin q)) (A h:ℕ) (P:Family 7) (s n:Term 7):=
  tape (fun j=>block F A h j P s n) (nrow h)
theorem length_ {q:ℕ} (F:CNF (Fin q)) (A h j:ℕ) (P:Family 7) (s n:Term 7):
    (tape (fun i=>block F A h i P s n) j).length=j*cells n A:=
  PermissionExposedRecordScan.tlen _ j _ (fun _ _=>PermissionExposedDoubleAt.length_ ..)
def program (P:Family 7) (s n:Term 7) (a:Layout d) (A H dst cap:Term d):Family d:=
  .each (nrowsT H) (PermissionExposedDoubleAt.program P s n a.up A.up H.up (idx d)
    (advance dst.up (idx d) (cellsT n A.up)) cap.up)

theorem printed {q:ℕ} (F:CNF (Fin q)) (three:∀C∈F,C.length≤3) (P:Family 7) (s n:Term 7) (a:Layout d) (A H dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (occ:H.eval v=total F)
    (nv:q≤A.eval v) (nr:F.length≤A.eval v) (nh:total F≤A.eval v)
    (source:a.end_.eval v≤dst.eval v) (room:dst.eval v+nrow (H.eval v)*cells n (A.eval v)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (batch F (A.eval v) (H.eval v) P s n) m
      (rows 0 m ((program P s n a A H dst cap).rows v)):=by
  let b:=fun j=>block F (A.eval v) (H.eval v) j P s n;let L:=cells n (A.eval v);let k:=(nrowsT H).eval v
  let dest:=advance dst.up (idx d) (cellsT n A.up)
  let body:=PermissionExposedDoubleAt.program P s n a.up A.up H.up (idx d) dest cap.up
  have len (j:ℕ):(tape b j).length=j*L:=length_ ..
  have count:k=nrow (H.eval v):=size_eval ..
  change Writes _ _ (tape b (nrow (H.eval v))) _ _
  rw [←count]
  apply PermissionExposedWriteLoop.printed (nrowsT H) body v m (a.end_.eval v) _ _ b source (by rw [len,size_eval];exact room)
  intro j hj mem keep
  let t:=extend v j
  have lv (c:Term d):c.up.eval t=c.eval v:=Term.lifted ..
  have ix:(idx d).eval t=j:=idx_eval ..
  have place_:dest.eval t=dst.eval v+j*L:=by rw [advance_eval,lv,ix,cells_eval,lv]
  have bound:dst.eval v+(j+1)*L≤cap.eval v:=(Nat.add_le_add_left (Nat.mul_le_mul_right L (hj.trans_eq count)) _).trans room
  have given:=PermissionExposedDoubleAt.written F three P s n a.up A.up H.up (idx d) dest cap.up t mem (lift (retained h keep) j) ((lv _).trans occ)
    (by rw [lv];exact nv) (by rw [lv];exact nr) (by rw [lv];exact nh) (by rw [ix,lv];exact hj.trans_eq count)
    (by change a.end_.up.eval t≤_;rw [lv,place_];omega)
    (by rw [place_,lv,lv];rw [Nat.succ_mul,←Nat.add_assoc] at bound;exact bound)
  simpa only [lv,ix,place_,len] using given

#print axioms printed
end Paper7.PermissionExposedDoubleBatch
