import Paper7.AlgebraPermissionExposedDoubleFrame

/-! Each complete request uses one row address for both its fields.
The row decoder enumerates the original three sample axes physically. -/
namespace Paper7.PermissionExposedDoubleAt
open DefinitionalCNF PermissionDiagonalOrder PermissionExposedSourceLocation PermissionExposedWriting
  PermissionTransferGridSearch PermissionTransferTables PermissionTransferRankList PermissionTransferLocatedCell
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open scoped Classical

noncomputable def point (h j:ℕ):ℕ×ℕ×ℕ:=
  if ok:j<nrow h then natural (axes h ⟨j,ok⟩) else (0,0,0)
noncomputable def block {q:ℕ} (F:CNF (Fin q)) (A h j:ℕ) (P:Family 7) (s n:Term 7):=
  let b:=point h j
  PermissionExposedDoubleFrame.bytes_ F A b.1 b.2.1 b.2.2 P s n
theorem length_ {q:ℕ} (F:CNF (Fin q)) (A h j:ℕ) (P:Family 7) (s n:Term 7):
    (block F A h j P s n).length=PermissionExposedDoubleFrame.cells n A:=PermissionExposedDoubleFrame.length_ ..

def program (P:Family 7) (s n:Term 7) (a:Layout d) (A H i dst cap:Term d):Family d:=
  rowT H i (PermissionExposedDoubleFrame.program P s n a.up.up.up A.up.up.up (first_ d) (second_ d) (third_ d) dst.up.up.up cap.up.up.up)

theorem written {q:ℕ} (F:CNF (Fin q)) (three:∀C∈F,C.length≤3) (P:Family 7) (s n:Term 7) (a:Layout d)
    (A H i dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (occ:H.eval v=total F)
    (nv:q≤A.eval v) (nr:F.length≤A.eval v) (nh:total F≤A.eval v) (j:i.eval v<nrow (H.eval v))
    (early:a.end_.eval v≤dst.eval v) (room:dst.eval v+PermissionExposedDoubleFrame.cells n (A.eval v)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (block F (A.eval v) (H.eval v) (i.eval v) P s n) m
      (rows 0 m ((program P s n a A H i dst cap).rows v)):=by
  let u:=axes (H.eval v) ⟨i.eval v,j⟩;let b:=natural u;let t:=put v b
  have lv (c:Term d):c.up.up.up.eval t=c.eval v:=by simp only [t,put,Term.lifted]
  have xx:(first_ d).eval t=u.1.val:=first_value ..
  have yy:(second_ d).eval t=u.2.1.val:=second_value ..
  have zz:(third_ d).eval t=u.2.2.val:=third_value ..
  have top:H.eval v≤A.eval v:=occ ▸ nh
  have given:=PermissionExposedDoubleFrame.written F three P s n a.up.up.up A.up.up.up (first_ d) (second_ d) (third_ d)
    dst.up.up.up cap.up.up.up t m (lift (lift (lift h b.1) b.2.1) b.2.2)
    (by rw [lv];exact nv) (by rw [lv];exact nr) (by rw [lv];exact nh)
    (by rw [xx,lv];exact (Nat.le_of_lt_succ u.1.isLt).trans top)
    (by rw [yy,lv];exact (Nat.le_of_lt_succ u.2.1.isLt).trans top)
    (by rw [zz,lv];exact (Nat.le_of_lt_succ u.2.2.isLt).trans top)
    (by change a.end_.up.up.up.eval t≤_;rw [lv,lv];exact early) (by rw [lv,lv,lv];exact room)
  rw [program,row_value H i _ v j,block,point,dif_pos j]
  simpa only [lv,xx,yy,zz] using given

#print axioms written
end Paper7.PermissionExposedDoubleAt
