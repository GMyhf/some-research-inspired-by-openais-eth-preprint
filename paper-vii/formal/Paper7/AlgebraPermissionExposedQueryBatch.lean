import Paper7.AlgebraPermissionExposedQueryAt

/-! The one fixed row program writes the whole nonadaptive batch in
the very same sample order used by the interpolation matrix. Its
source is unchanged while it fills each successive physical frame. -/
namespace Paper7.PermissionExposedQueryBatch
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedSourceLocation PermissionExposedWriting
  PermissionExposedSheetBudget PermissionExposedLinkBlocks PermissionExposedWriteLoop PermissionTransferTables PermissionTransferGeneratedTables
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open scoped Classical

def span (k:ℕ):=6*k+2
def spanT (k:Term d):=((Term.constant 6).times k).plus (.constant 2)
theorem size_ (k:Term d) (v:Fin d→ℕ):(spanT k).eval v=span (k.eval v):=by simp only [spanT,span,Term.plus,Term.times_value,Term.eval,Bin.eval]
noncomputable def block {n:ℕ} (F:CNF (Fin n)) (A h j:ℕ):=PermissionExposedProtectedFrame.bytes (PermissionExposedQueryAt.contents F h j) (bytes A)
noncomputable def batch {n:ℕ} (F:CNF (Fin n)) (A h:ℕ):=tape (block F A h) (nrow h)
theorem length_ {n:ℕ} (F:CNF (Fin n)) (A h j:ℕ):(tape (block F A h) j).length=j*span (bytes A):=
  PermissionExposedRecordScan.tlen _ j _ (fun _ _=>PermissionExposedProtectedFrame.span ..)
def program (a:Layout d) (A H dst cap:Term d):Family d:=
  .each (nrowsT H) (PermissionExposedQueryAt.program a.up A.up H.up (idx d)
    (advance dst.up (idx d) (spanT (boundT A.up))) cap.up)

theorem printed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (A H dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (occ:H.eval v=total F)
    (nv:n≤A.eval v) (nr:F.length≤A.eval v) (nh:total F≤A.eval v)
    (source:a.end_.eval v≤dst.eval v) (room:dst.eval v+nrow (H.eval v)*span (bytes (A.eval v))≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (batch F (A.eval v) (H.eval v)) m
      (rows 0 m ((program a A H dst cap).rows v)):=by
  let b:=block F (A.eval v) (H.eval v);let L:=span (bytes (A.eval v));let k:=(nrowsT H).eval v
  let dest:=advance dst.up (idx d) (spanT (boundT A.up))
  let body:=PermissionExposedQueryAt.program a.up A.up H.up (idx d) dest cap.up
  have len (j:ℕ):(tape b j).length=j*L:=length_ .. 
  have count:k=nrow (H.eval v):=size_eval ..
  change Writes _ _ (tape b (nrow (H.eval v))) _ _
  rw [←count]
  apply PermissionExposedWriteLoop.printed (nrowsT H) body v m (a.end_.eval v) _ _ b source (by rw [len,size_eval];exact room)
  intro j hj mem keep
  let t:=extend v j
  have lv (c:Term d):c.up.eval t=c.eval v:=Term.lifted ..
  have ix:(idx d).eval t=j:=idx_eval ..
  have place_:dest.eval t=dst.eval v+j*L:=by rw [advance_eval,lv,ix,size_,evaluated,lv]
  have bound:dst.eval v+(j+1)*L≤cap.eval v:=(Nat.add_le_add_left (Nat.mul_le_mul_right L (hj.trans_eq count)) _).trans room
  have ready:=lift (retained h keep) j
  have given:=PermissionExposedQueryAt.written F three a.up A.up H.up (idx d) dest cap.up t mem ready ((lv _).trans occ)
    (by rw [lv];exact nv) (by rw [lv];exact nr) (by rw [lv];exact nh) (by rw [ix,lv];exact hj.trans_eq count)
    (by change a.end_.up.eval t≤_;rw [lv,place_];omega)
    (by rw [place_,lv,lv];rw [Nat.succ_mul,←Nat.add_assoc] at bound;rw [Nat.add_assoc (dst.eval v+j*L) _ 2];exact bound)
  simpa only [lv,ix,place_,len] using given

#print axioms printed
end Paper7.PermissionExposedQueryBatch
