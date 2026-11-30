import Paper7.AlgebraPermissionExposedProtectedFrame
import Paper7.AlgebraPermissionTransferGeneratedTables

/-! A real bounded clock locates the same three public sample axes
as the return-grid solver. The full signed query is framed without
preloading its byte length. -/
namespace Paper7.PermissionExposedQueryAt
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedUsed PermissionExposedSourceLocation PermissionExposedWriting
  PermissionExposedScheduledSigned PermissionExposedSheetBudget PermissionTransferGridSearch PermissionTransferTables
  PermissionTransferRankList PermissionTransferLocatedCell
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical

noncomputable def contents {n:ℕ} (F:CNF (Fin n)) (h j:ℕ):List Bool:=
  if yes:j<nrow h then
    let s:=axes h ⟨j,yes⟩
    sheet F s.1.val s.2.1.val s.2.2.val
  else []
def scope (a:Layout d) (K dst cap:Term d):Family (d+3):=
  PermissionExposedProtectedFrame.program
    (fun t=>PermissionExposedUnadvisedQuery.program a.up.up.up (first_ d) (second_ d) (third_ d) t cap.up.up.up)
    K.up.up.up dst.up.up.up
def program (a:Layout d) (A H i dst cap:Term d):Family d:=rowT H i (scope a (boundT A) dst cap)

theorem written {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (A H i dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (occ:H.eval v=total F)
    (nv:n≤A.eval v) (nr:F.length≤A.eval v) (nh:total F≤A.eval v) (j:i.eval v<nrow (H.eval v))
    (early:a.end_.eval v≤dst.eval v) (room:dst.eval v+6*bytes (A.eval v)+2≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (PermissionExposedProtectedFrame.bytes (contents F (H.eval v) (i.eval v)) (bytes (A.eval v))) m
      (rows 0 m ((program a A H i dst cap).rows v)):=by
  let sample:=axes (H.eval v) ⟨i.eval v,j⟩
  let axes_:=natural sample;let t:=put v axes_;let K:=boundT A
  have lv (c:Term d):c.up.up.up.eval t=c.eval v:=by simp only [t,put,Term.lifted]
  have xx:(first_ d).eval t=sample.1.val:=first_value ..
  have yy:(second_ d).eval t=sample.2.1.val:=second_value ..
  have zz:(third_ d).eval t=sample.2.2.val:=third_value ..
  have kv:K.up.up.up.eval t=bytes (A.eval v):=(lv _).trans (evaluated ..)
  let xs:=sheet F sample.1.val sample.2.1.val sample.2.2.val
  have top:H.eval v≤A.eval v:=occ ▸ nh
  have fits:xs.length≤bytes (A.eval v):=PermissionExposedSheetBudget.fits F _ _ _ _ nv nr nh
    ((Nat.le_of_lt_succ sample.1.isLt).trans top) ((Nat.le_of_lt_succ sample.2.1.isLt).trans top) ((Nat.le_of_lt_succ sample.2.2.isLt).trans top)
  have ready:Ready F a.up.up.up t m:=lift (lift (lift h (axes_.1)) axes_.2.1) axes_.2.2
  let P:=fun u=>PermissionExposedUnadvisedQuery.program a.up.up.up (first_ d) (second_ d) (third_ d) u cap.up.up.up
  have each_ (u:Term (d+3)) (space:a.end_.eval v≤u.eval t) (budget:u.eval t+K.up.up.up.eval t≤cap.eval v) (mem:ℤ→Bool)
      (keep:agree (a.end_.eval v) mem m):Writes (cap.eval v) (u.eval t) xs mem (rows 0 mem ((P u).rows t)):=by
    have saved:=retained ready (by change agree (a.end_.up.up.up.eval t) mem m;rw [lv];exact keep)
    have out:=PermissionExposedUnadvisedQuery.printed F three a.up.up.up (first_ d) (second_ d) (third_ d) u cap.up.up.up t mem saved
      (by change a.end_.up.up.up.eval t≤_;rw [lv];exact space)
      (by rw [xx,yy,zz,lv];change u.eval t+xs.length≤_;rw [kv] at budget;omega)
    simpa only [xx,yy,zz,lv] using out
  have write_:=PermissionExposedProtectedFrame.printed P K.up.up.up dst.up.up.up t m xs (a.end_.eval v) (cap.eval v)
    (by rw [lv];exact early) (by rw [kv];exact fits) (by rw [lv,kv];exact room) each_
  rw [kv,lv] at write_
  rw [program,row_value H i _ v j,contents,dif_pos j]
  exact write_

#print axioms written
end Paper7.PermissionExposedQueryAt
