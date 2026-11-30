import Paper7.NativeMersenneAcquire

/-! Physical Cauchy operations specialized to the unit probe. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativeBinary NativeCauchy NativeCauchyMachine PermissionJetRingRegisters PermissionJetProductCell Polynomial
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Polynomial

variable (S:Slots k) (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (ed:S.e.eval v=n+1) (fit:Geometry (S.w.eval v) (S.ell.eval v) (n+1) (S.base.eval v) (S.table.eval v))
    {m:ℤ→Bool} {regs:Reg→Option (AlgebraWord f (S.w.eval v) (S.ell.eval v))}
    (old:View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v) m regs)
    (o:Term k) (d:Reg) {h:ℕ} (C T O:Word h) (L_:S.L.eval v=2^h)
    (coord:S.center.eval v=C.val) (row:S.t.eval v=T.val) (omit_:o.eval v=O.val)

include ed fit in
theorem inputs_fit:
    0+NativeJetStore.size (S.w.eval v) (S.ell.eval v) (n+1)≤S.cap.eval v+1 ∧
    S.table.eval v+S.w.eval v*((n+1)*(n+1)*(n+1))≤S.cap.eval v+1:=by
  rw [cap_value,ed];have t:=fit.table;have o:=fit.one;omega

include ed fit old L_ coord row omit_ in
theorem sampled:
    View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v)
      (rows 0 m ((sample S o d).rows v)) (Function.update regs d (some (probe _ C T O 1))):=by
  obtain ⟨a,t⟩:=inputs_fit S v ed fit
  exact returned S v f hm deg ed fit old _ d _ (probe_value _ _ _ _ _ _ _ (.constant 0) _ _ v f hm deg ed
    C T O L_ coord row omit_ m 1 a t old.one old.table)

include ed fit old L_ coord row omit_ in
theorem moded (b:Term k) (different:T≠O):
    View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v)
      (rows 0 m ((coefficient S o b d).rows v)) (Function.update regs d (some (mode C T O 2 (b.eval v) 1))):=by
  obtain ⟨a,t⟩:=inputs_fit S v ed fit
  exact returned S v f hm deg ed fit old _ d _ (mode_value _ _ _ _ _ _ _ (.constant 2) _ (.constant 0) _ _ v f hm deg ed
    C T O different L_ coord row omit_ m 1 a t old.one old.table)

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.moded
