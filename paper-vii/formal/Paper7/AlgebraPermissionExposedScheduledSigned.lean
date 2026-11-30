import Paper7.AlgebraPermissionExposedSampleSizes
import Paper7.AlgebraPermissionExposedMeasuredLayout

/-! q and R for this very sample are computed from the emitted core,
then converted to the exact number of physical singleton fillers.
The same fixed program prints the complete standard padded file. -/
set_option maxHeartbeats 1000000
namespace Paper7.PermissionExposedScheduledSigned
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedTrimmedRecords PermissionExposedPathLetters
  PermissionExposedSignedSerializer PermissionExposedLinkBlocks PermissionExposedSampleSizes
  PermissionExposedMeasuredLayout PermissionExposedScheduleRun PermissionExposedAllocationBudget
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical

def program (a:Layout d) (V H x y z dst cap_:Term d):Family d:=
  let k:=lengthT x y z;let nv:=coreVars V H k;let nm:=coreVars a.rows_ H k;let h:=eT H k
  let body:=PermissionExposedMeasuredSigned.program a.up.up V.up.up H.up.up x.up.up y.up.up z.up.up
    (uT (idx d).up (idx (d+1)) h.up.up) dst.up.up cap_.up.up
  PermissionExposedScheduleRun.family body (PermissionExposedMeasuredSigned.high cap_) (highT nv nm h) (lowT nv nm h)
    (PermissionExposedMeasuredSigned.high cap_)
noncomputable def sheet {n:ℕ} (F:CNF (Fin n)) (x y z:ℕ):=
  PermissionIndexedFile.write (target F x y z (fillers (formula F x y z)))

theorem printed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (V H x y z dst cap_:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (used:V.eval v=Fintype.card (Used F)) (occ:H.eval v=total F)
    (space:a.end_.eval v≤dst.eval v) (room:dst.eval v+(sheet F (x.eval v) (y.eval v) (z.eval v)).length≤cap_.eval v):
    Writes (cap_.eval v) (dst.eval v) (sheet F (x.eval v) (y.eval v) (z.eval v)) m
      (rows 0 m ((program a V H x y z dst cap_).rows v)):=by
  let k:=lengthT x y z;let nv:=coreVars V H k;let nm:=coreVars a.rows_ H k;let hz:=eT H k
  let G:=formula F (x.eval v) (y.eval v) (z.eval v)
  let Z:=lowT nv nm hz;let U:=highT nv nm hz
  let b:=PermissionExposedMeasuredSigned.high cap_
  let S:=PermissionExposedGeometry.s G;let M:=PermissionExposedGeometry.m G
  let q:=bins S M;let R:=cap S M
  let t:=extend (extend v q) R
  let u:=uT (idx d).up (idx (d+1)) hz.up.up
  let body:=PermissionExposedMeasuredSigned.program a.up.up V.up.up H.up.up x.up.up y.up.up z.up.up u dst.up.up cap_.up.up
  let mid:=rows 0 m ((PermissionExposedScheduleFields.both b U Z (boundT U)).rows v)
  have ks:k.eval v=length (x.eval v) (y.eval v) (z.eval v):=len_eval ..
  have nvars:nv.eval v=Fintype.card (Used F)+total (trimmed F)*length (x.eval v) (y.eval v) (z.eval v):=by
    change V.eval v+(H.times k).eval v=_;rw [Term.times_value,used,occ,ks,ports]
  have mrows:nm.eval v=G.length:=by
    change a.rows_.eval v+(H.times k).eval v=_;rw [Term.times_value,h.rows_,occ,ks];exact (row_count ..).symm
  have nedge:hz.eval v=total G:=by rw [e_eval,occ,ks];exact (occurrences ..).symm
  have ps:=source_sizes G nv nm hz v nvars mrows nedge
  have given:=PermissionExposedScheduleRun.run body S M b U Z b v m ps.1 ps.2
  obtain ⟨prev,next_⟩:=given
  have survive:agree (cap_.eval v+1) mid m:=prev
  have nice:=lift (lift (retained h (fun j hj=>survive j (by omega))) q) R
  have lv (T:Term d):T.up.up.eval t=T.eval v:=by simp only [t,Term.lifted]
  have qv:(idx d).up.eval t=q:=by simp only [t,Term.lifted,idx_eval]
  have rv:(idx (d+1)).eval t=R:=idx_eval ..
  have filler:u.eval t=fillers G:=by
    rw [u_eval,qv,rv,lv,nedge,half_mass]
    rfl
  let file_:=fun X Y Z U=>PermissionIndexedFile.write (target F X Y Z U)
  have eq:file_ (x.up.up.eval t) (y.up.up.eval t) (z.up.up.eval t) (u.eval t)=sheet F (x.eval v) (y.eval v) (z.eval v):=by
    rw [lv,lv,lv,filler];rfl
  have selected:=PermissionExposedMeasuredSigned.printed F three a.up.up V.up.up H.up.up x.up.up y.up.up z.up.up u dst.up.up cap_.up.up t mid nice
    ((lv _).trans used) ((lv _).trans occ)
    (by change a.end_.up.up.eval t≤_;rw [lv,lv];exact space)
    (by change dst.up.up.eval t+(file_ _ _ _ _).length≤_;rw [eq,lv,lv];exact room)
  change Writes _ _ (file_ _ _ _ _) _ _ at selected
  rw [eq] at selected
  have writes:Writes (cap_.eval v) (dst.eval v) (sheet F (x.eval v) (y.eval v) (z.eval v)) mid (rows 0 mid (body.rows t)):=by
    simpa only [lv] using selected
  exact PermissionExposedPhysicalLiteral.transport _ _ _ m _ _ (by omega) next_ (PermissionExposedMeasuredSigned.prior survive writes)

#print axioms printed
end Paper7.PermissionExposedScheduledSigned
