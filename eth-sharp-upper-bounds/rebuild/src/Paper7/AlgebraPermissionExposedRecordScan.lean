import Paper7.AlgebraPermissionExposedSourceLocation
import Paper7.AlgebraPermissionExposedWriteLoop

/-! A unique physically tested source index may control a writer.
All other candidate branches preserve the true output window as well
as the original source prefix. -/
namespace Paper7.PermissionExposedRecordScan
open PermissionExposedWriting PermissionExposedParameterScan PermissionExposedWriteLoop
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree CircuitLanguages.Preparation ResidueVerdict

theorem writes (F:Family (d+1)) (n cap:Term d) (pred:Term (d+1)→Family (d+1))
    (v:Fin d→ℕ) (m:ℤ→Bool) (N x dst:ℕ) (xs:List Bool) (inside:x<n.eval v) (low:N≤dst) (room:dst+xs.length≤cap.eval v)
    (key:∀i<n.eval v,Works N (pred (flag F n cap).up) (flag F n cap).up (extend v i) m (decide (x=i)))
    (body:Writes (cap.eval v) dst xs m (rows 0 m (F.rows (extend v x)))):
    Writes (cap.eval v) dst xs m (rows 0 m ((code F n cap pred).rows v)):=by
  have keep:agree N (rows 0 m (F.rows (extend v x))) m:=fun i hi=>body.2 i (by omega) (Or.inl (hi.trans_le low))
  have eq:=selected F n cap pred v m N x (by omega) inside key keep
  exact PermissionExposedPhysicalLiteral.transport _ _ _ _ _ _ (by omega) eq body

theorem tlen (f:ℕ→List Bool) (n w:ℕ) (eq:∀j<n,(f j).length=w): (tape f n).length=n*w:=by
  induction n with
  | zero=>simp [tape]
  | succ n ih=>rw [extend_,List.length_append,ih (fun j hj=>eq j (by omega)),eq n (by omega),Nat.succ_mul]

#print axioms writes
end Paper7.PermissionExposedRecordScan
