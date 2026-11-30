import Paper7.AlgebraPermissionWordExpression
import Paper7.NativeJetStore

/-! Actual add, subtract and multiply on full coefficient-ring arrays.
Every input and multiplication-table coefficient is read from memory. -/
namespace Paper7.NativeJetExpression
open PermissionWordExpression NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def operation (op:PermissionWordExpression.Op) (w ell e a b t d:Term k):Family k:=match op with
  | .add=>PermissionJetLinearPrint.fullT true w (ell.times e) a b d
  | .sub=>PermissionJetLinearPrint.fullT false w (ell.times e) a b d
  | .mul=>PermissionJetProductPrint.fullT w ell e a b t d

theorem operated (op:PermissionWordExpression.Op) (w ell e a b t d:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (x y:AlgebraWord f (w.eval v) (ell.eval v))
    (fit:fits (w.eval v) (ell.eval v) (n+1) (a.eval v) (b.eval v) (t.eval v) (d.eval v))
    (ax:rep f hm degree m (a.eval v) x) (by_:rep f hm degree m (b.eval v) y)
    (tc:tableHolds m (n+1) (t.eval v) (table (n:=n) f (w.eval v))):
    let out:=rows 0 m ((operation op w ell e a b t d).rows v)
    (∀j:ℕ,j < d.eval v → out j=m j) ∧ rep f hm degree out (d.eval v) (op.eval x y):=by
  cases op with
  | add=>
    simp only [operation,PermissionJetLinearPrint.printed,Term.times_value,ed,PermissionWordExpression.Op.eval]
    exact PermissionJetRingRegisters.linear f hm degree true m _ _ _ x y fit.1 fit.2.1 ax by_
  | sub=>
    simp only [operation,PermissionJetLinearPrint.printed,Term.times_value,ed,PermissionWordExpression.Op.eval]
    exact PermissionJetRingRegisters.linear f hm degree false m _ _ _ x y fit.1 fit.2.1 ax by_
  | mul=>
    simp only [operation,PermissionJetProductPrint.printed,ed,PermissionWordExpression.Op.eval]
    exact multiply f hm degree m _ _ _ _ x y fit ax by_ tc

end Paper7.NativeJetExpression
#print axioms Paper7.NativeJetExpression.operated
