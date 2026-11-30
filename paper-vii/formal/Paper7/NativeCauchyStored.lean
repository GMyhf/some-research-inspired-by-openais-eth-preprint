import Paper7.NativeCauchyProbe

/-! Write an entire computed original Cauchy probe to a live register.
Only that register changes below the caller's computed memory ceiling. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def stored (w ell e L center t excluded a table d cap:Term k):Family k:=
  .seq (probeCode w ell e L center t excluded a table cap)
    (copyTemplate (NativeJetStore.sizeT w ell e) (bankT w ell e cap 2) d)

theorem stored_value (w ell e L center t excluded a table_ d cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    {p:ℕ} (C T O:Word p) (power:L.eval v=2^p)
    (cv:center.eval v=C.val) (tv:t.eval v=T.val) (ov:excluded.eval v=O.val)
    (mem:ℤ→Bool) (z:AlgebraWord f (w.eval v) (ell.eval v))
    (ha:a.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1)
    (ht:table_.eval v+w.eval v*((r+1)*(r+1)*(r+1))≤cap.eval v+1)
    (hd:d.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1)
    (az:rep f hm degree mem (a.eval v) z)
    (tc:tableHolds mem (r+1) (table_.eval v) (PermissionJetRingRegisters.table (n:=r) f (w.eval v))):
    let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
    let out:=rows 0 mem ((stored w ell e L center t excluded a table_ d cap).rows v)
    (∀j:ℕ,j≤cap.eval v → (j<d.eval v ∨ d.eval v+S≤j) → out j=mem j) ∧
      rep f hm degree out (d.eval v) (probe _ C T O z):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  let base:=cap.eval v+2*S+1
  let mid:=rows 0 mem ((probeCode w ell e L center t excluded a table_ cap).rows v)
  have first:=probe_value w ell e L center t excluded a table_ cap v f hm degree ed C T O power cv tv ov mem z ha ht az tc
  have bv:(bankT w ell e cap 2).eval v=base:=by
    simp only [bankT,firstT,offsetT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed]
    rfl
  have sz:(NativeJetStore.sizeT w ell e).eval v=S:=by
    simp only [NativeJetStore.sizeT,Term.times_value,ed]
    rfl
  have result_:=NativeJetStore.copied f hm degree mid base (d.eval v) (probe _ C T O z)
    (Or.inr (by change d.eval v+S≤base;unfold base;omega)) first.2
  dsimp only
  simp only [stored,Family.rows,rows_append,copy_template,bv,sz]
  refine ⟨?_,result_⟩
  intro j hj outside
  exact (copy_other S base (d.eval v) j mid outside).trans (first.1 j hj)

#print axioms stored_value
end Paper7.NativeCauchyMachine
