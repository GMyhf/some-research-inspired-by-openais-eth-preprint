import Paper7.NativeDyadicJetCoefficients
import Paper7.FinitePrecisionNativeModes

/-! The original normalized Cauchy affine factor is physically
computed from its two original public endpoints and the actual ring
argument. The normalizer and both coefficient arrays are generated. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def firstT (cap:Term k):Term k:=cap.plus (.constant 1)
def slopeT (w ell e cap:Term k):Term k:=(firstT cap).plus (NativeJetStore.sizeT w ell e)
def workT (w ell e cap:Term k):Term k:=cap.plus ((Term.constant 2).times (NativeJetStore.sizeT w ell e))
def factor (w ell e L t q a table d cap:Term k):Family k:=
  let c:=firstT cap;let s:=slopeT w ell e cap;let b:=workT w ell e cap
  .seq (NativeDyadic.coefficients w ell e L t q c b)
    (.seq (NativeJetStore.productT w ell e s a table s b)
      (NativeJetStore.linearT true w ell e c s d b))

theorem factor_value (w ell e L t q a table_ d cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    {p:ℕ} (T Q:Word p) (power:L.eval v=2^p) (tv:t.eval v=T.val) (qv:q.eval v=Q.val)
    (mem:ℤ→Bool) (z:AlgebraWord f (w.eval v) (ell.eval v))
    (ha:a.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1)
    (ht:table_.eval v+w.eval v*((r+1)*(r+1)*(r+1))≤cap.eval v+1)
    (hd:d.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1)
    (az:rep f hm degree mem (a.eval v) z)
    (tc:tableHolds mem (r+1) (table_.eval v) (PermissionJetRingRegisters.table (n:=r) f (w.eval v))):
    let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
    let out:=rows 0 mem ((factor w ell e L t q a table_ d cap).rows v)
    (∀j:ℕ,j≤cap.eval v → (j<d.eval v ∨ d.eval v+S≤j) → out j=mem j) ∧
    rep f hm degree out (d.eval v) (deltaUnit T Q z):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  let c:=cap.eval v+1;let s:=c+S;let b:=cap.eval v+2*S
  have cv:(firstT cap).eval v=c:=rfl
  have sv:(slopeT w ell e cap).eval v=s:=by
    simp only [slopeT,firstT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  have bv:(workT w ell e cap).eval v=b:=by
    simp only [workT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  let m0:=rows 0 mem ((NativeDyadic.coefficients w ell e L t q (firstT cap) (workT w ell e cap)).rows v)
  have coeff:=NativeDyadic.computed w ell e L t q (firstT cap) (workT w ell e cap) v f hm degree ed
    T Q power tv qv mem (by rw [cv,bv];unfold c b;omega)
  dsimp only at coeff
  rw [cv,bv] at coeff
  have old (j:ℕ) (hj:j<cap.eval v+1):m0 j=mem j:=
    coeff.1 j (by unfold b;omega) (Or.inl (by exact hj))
  have zz:=PermissionJetRingRegisters.unchanged f hm degree z old ha az
  have table0:=table_keep _ mem m0 old ht tc
  have multiplied:=NativeJetStore.product_value f hm degree m0 s (a.eval v) (table_.eval v) s b
    (slope T Q:AlgebraWord f (w.eval v) (ell.eval v)) z
    ⟨by change s+S≤b+1;unfold s c b;omega,
      by change a.eval v+S≤b+1;unfold b;omega,by unfold b;omega⟩
    (by unfold s c b;omega) coeff.2.2 zz table0
  let m1:=rows 0 m0 (NativeJetStore.product (w.eval v) (ell.eval v) (r+1) s (a.eval v) (table_.eval v) s b)
  have cc:=NativeJetStore.keep f hm degree (oddGap T Q:AlgebraWord f (w.eval v) (ell.eval v))
    multiplied.1 (by unfold c b;omega : c+S≤b+1) (Or.inl le_rfl) coeff.2.1
  have added:=NativeJetStore.linear_value f hm degree true m1 c s (d.eval v) b
    (oddGap T Q:AlgebraWord f (w.eval v) (ell.eval v)) ((slope T Q:AlgebraWord f (w.eval v) (ell.eval v))*z)
    (by unfold c b;omega) (by unfold s c b;omega) (by unfold b;omega) cc multiplied.2
  dsimp only;simp only [factor,Family.rows,rows_append,NativeJetStore.product_rows,NativeJetStore.linear_rows,cv,sv,bv,ed]
  refine ⟨?_,?_⟩
  · intro j hj away
    exact ((added.1 j (by unfold b;omega) away).trans
      (multiplied.1 j (by unfold b;omega) (Or.inl (by unfold s c;omega)))).trans (old j (by omega))
  · simpa only [act,if_true,deltaUnit] using added.2

#print axioms factor_value
end Paper7.NativeCauchyMachine
