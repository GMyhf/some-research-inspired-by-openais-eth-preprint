import Paper7.NativeCauchyRatio
import Paper7.NativeJetPublicPower

/-! The original mode coefficient is one actual program: compute the
complete original probe, generate the true ratio, execute its public
mode exponent and multiply the two full growing coordinate arrays. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def modeCode (w ell e L center t excluded stride count a table cap:Term k):Family k:=
  let b:=bankT w ell e cap;let c:=offsetT w ell e cap
  .seq (.seq (.seq
    (probeCode w ell e L center t excluded a table cap)
    (ratioCode w ell e L t excluded stride a table (c 3)))
    (NativeJetPublicPower.codeT w ell e (b 3) table (c 4) count))
    (NativeJetStore.productT w ell e (b 2) (NativeJetPublicPower.baseT w (c 4)) table (b 2)
      (NativeJetPublicPower.limitT w ell e (c 4)))

theorem mode_value (w ell e L center t excluded stride count a table_ cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    {p:ℕ} (C T O:Word p) (different:T≠O) (power:L.eval v=2^p)
    (cv:center.eval v=C.val) (tv:t.eval v=T.val) (ov:excluded.eval v=O.val)
    (mem:ℤ→Bool) (z:AlgebraWord f (w.eval v) (ell.eval v))
    (ha:a.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1)
    (ht:table_.eval v+w.eval v*((r+1)*(r+1)*(r+1))≤cap.eval v+1)
    (az:rep f hm degree mem (a.eval v) z)
    (tc:tableHolds mem (r+1) (table_.eval v) (PermissionJetRingRegisters.table (n:=r) f (w.eval v))):
    let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
    let out:=rows 0 mem ((modeCode w ell e L center t excluded stride count a table_ cap).rows v)
    (∀j:ℕ,j≤cap.eval v → out j=mem j) ∧
    rep f hm degree out (cap.eval v+2*S+1) (mode C T O (stride.eval v) (count.eval v) z):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  let b:ℕ→ℕ:=fun j=>cap.eval v+j*S+1
  let c:ℕ→ℕ:=fun j=>cap.eval v+j*S
  let pb:=NativeJetPublicPower.base (w.eval v) (c 4)
  let finish:=NativeJetPublicPower.limit (w.eval v) (ell.eval v) (r+1) (c 4)
  have bv (j:ℕ):(bankT w ell e cap j).eval v=b j:=by
    simp only [bankT,firstT,offsetT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  have capv (j:ℕ):(offsetT w ell e cap j).eval v=c j:=by
    simp only [offsetT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  have pbv:(NativeJetPublicPower.baseT w (offsetT w ell e cap 4)).eval v=pb:=by
    simp only [NativeJetPublicPower.baseT,Term.plus,Term.eval,Bin.eval,capv];rfl
  have fv:(NativeJetPublicPower.limitT w ell e (offsetT w ell e cap 4)).eval v=finish:=by
    simp only [NativeJetPublicPower.limitT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,pbv,ed];rfl
  let P:AlgebraWord f (w.eval v) (ell.eval v):=probe _ C T O z
  let R:AlgebraWord f (w.eval v) (ell.eval v):=ratio T O (stride.eval v) z
  let m1:=rows 0 mem ((probeCode w ell e L center t excluded a table_ cap).rows v)
  have pr:=probe_value w ell e L center t excluded a table_ cap v f hm degree ed C T O power cv tv ov mem z ha ht az tc
  have old1 (j:ℕ) (hj:j<cap.eval v+1):m1 j=mem j:=pr.1 j (by omega)
  have z1:=PermissionJetRingRegisters.unchanged f hm degree z old1 ha az
  have table1:=table_keep _ mem m1 old1 ht tc
  let m2:=rows 0 m1 ((ratioCode w ell e L t excluded stride a table_ (offsetT w ell e cap 3)).rows v)
  have ra:=ratio_value w ell e L t excluded stride a table_ (offsetT w ell e cap 3)
    v f hm degree ed T O different power tv ov m1 z
    (by rw [capv];unfold c;omega) (by rw [capv];unfold c;omega) z1 table1
  dsimp only at ra
  rw [capv] at ra
  have P2:=PermissionJetRingRegisters.unchanged f hm degree P
    (fun j hj=>ra.1 j (by omega)) (by unfold b c;omega : b 2+S≤c 3+1) pr.2
  have old2 (j:ℕ) (hj:j<cap.eval v+1):m2 j=mem j:=
    (ra.1 j (by unfold c;omega)).trans (old1 j hj)
  have table2:=table_keep _ mem m2 old2 ht tc
  let m3:=rows 0 m2 (NativeJetPublicPower.code (w.eval v) (ell.eval v) (r+1) (b 3) (table_.eval v) (c 4) (count.eval v))
  have pow_:=NativeJetPublicPower.value f hm degree m2 (b 3) (table_.eval v) (c 4) (count.eval v) R
    (by unfold b c;omega) (by unfold c;omega) ra.2 table2
  have P3:=PermissionJetRingRegisters.unchanged f hm degree P
    (fun j hj=>pow_.1 j (by omega)) (by unfold b c;omega : b 2+S≤c 4+1) P2
  have old3 (j:ℕ) (hj:j<cap.eval v+1):m3 j=mem j:=
    (pow_.1 j (by unfold c;omega)).trans (old2 j hj)
  have table3:=table_keep _ mem m3 old3 ht tc
  have result_:=NativeJetStore.product_value f hm degree m3 (b 2) pb (table_.eval v) (b 2) finish P (R^count.eval v)
    ⟨by change b 2+S≤finish+1;unfold b finish NativeJetPublicPower.limit NativeJetPublicPower.base c;omega,
      by change pb+S≤finish+1;unfold pb finish NativeJetPublicPower.limit;omega,
      by unfold finish NativeJetPublicPower.limit NativeJetPublicPower.base c;omega⟩
    (by unfold b finish NativeJetPublicPower.limit NativeJetPublicPower.base c;omega) P3 pow_.2 table3
  dsimp only;simp only [modeCode,Family.rows,rows_append,NativeJetPublicPower.printed,NativeJetStore.product_rows,bv,capv,pbv,fv,ed]
  refine ⟨?_,result_.2⟩
  intro j hj
  exact (result_.1 j (by unfold finish NativeJetPublicPower.limit NativeJetPublicPower.base c;omega)
    (Or.inl (by unfold b;omega))).trans (old3 j (by omega))

#print axioms mode_value
end Paper7.NativeCauchyMachine
