import Paper7.NativeGuardLive
import Paper7.NativeJetRangeFrame

/-! A disabled computation returns the already physically initialized
zero register; the active case returns every computed coordinate. -/
namespace Paper7.NativeGuardLive
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

theorem represented (F:Family k) (flag live dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell:ℕ) (m:ℤ→Bool) (x:AlgebraWord f w ell)
    (fit:dest.eval v+NativeJetStore.size w ell (n+1)≤live.eval v+1)
    (zero:rep f hm degree m (dest.eval v) (0:AlgebraWord f w ell))
    (active:m (flag.eval v)=true → rep f hm degree (rows 0 m (F.rows v)) (dest.eval v) x):
    rep f hm degree (rows 0 m ((code F flag live).rows v)) (dest.eval v)
      (if m (flag.eval v) then x else 0):=by
  cases bit:m (flag.eval v)
  · simp only [Bool.false_eq_true,if_false]
    apply NativeJetStore.range_frame f hm degree (0:AlgebraWord f w ell) (m:=m) ?_ zero
    intro j _ hj
    have exact_:=value F flag live v m j (by omega)
    simpa only [bit,Bool.false_eq_true,if_false] using exact_
  · simp only [if_true]
    apply NativeJetStore.range_frame f hm degree x (m:=rows 0 m (F.rows v)) ?_ (active bit)
    intro j _ hj
    have exact_:=value F flag live v m j (by omega)
    simpa only [bit,if_true] using exact_

#print axioms represented
end Paper7.NativeGuardLive
