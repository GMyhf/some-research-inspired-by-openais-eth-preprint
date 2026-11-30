import Paper7.NativeCauchyDenominator

/-! The entire original public Cauchy probe is computed from its
center, row endpoint, omitted endpoint and actual ring argument.
All normalization coefficients and the denominator inverse are generated. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial BigOperators

def offsetT (w ell e cap:Term k) (j:ℕ):Term k:=cap.plus ((Term.constant j).times (NativeJetStore.sizeT w ell e))
def bankT (w ell e cap:Term k) (j:ℕ):Term k:=firstT (offsetT w ell e cap j)
def probeCode (w ell e L center t excluded a table cap:Term k):Family k:=
  let b:=bankT w ell e cap;let c:=offsetT w ell e cap
  .seq (.seq (.seq (.seq
    (denominator w ell e L center table cap)
    (product w ell e L t excluded a table (c 2)))
    (NativeDyadic.coefficients w ell e L t excluded (b 3) (c 5)))
    (NativeJetStore.productT w ell e (b 1) (b 4) table (b 4) (c 5)))
    (NativeJetStore.productT w ell e (b 4) (b 2) table (b 2) (c 5))

theorem probe_value (w ell e L center t excluded a table_ cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    {p:ℕ} (C T O:Word p) (power:L.eval v=2^p)
    (cv:center.eval v=C.val) (tv:t.eval v=T.val) (ov:excluded.eval v=O.val)
    (mem:ℤ→Bool) (z:AlgebraWord f (w.eval v) (ell.eval v))
    (ha:a.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1)
    (ht:table_.eval v+w.eval v*((r+1)*(r+1)*(r+1))≤cap.eval v+1)
    (az:rep f hm degree mem (a.eval v) z)
    (tc:tableHolds mem (r+1) (table_.eval v) (PermissionJetRingRegisters.table (n:=r) f (w.eval v))):
    let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
    let out:=rows 0 mem ((probeCode w ell e L center t excluded a table_ cap).rows v)
    (∀j:ℕ,j≤cap.eval v → out j=mem j) ∧
    rep f hm degree out (cap.eval v+2*S+1) (probe _ C T O z):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  let b:ℕ→ℕ:=fun j=>cap.eval v+j*S+1
  let c:ℕ→ℕ:=fun j=>cap.eval v+j*S
  have bv (j:ℕ):(bankT w ell e cap j).eval v=b j:=by
    simp only [bankT,firstT,offsetT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  have capv (j:ℕ):(offsetT w ell e cap j).eval v=c j:=by
    simp only [offsetT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  let D:AlgebraWord f (w.eval v) (ell.eval v):=Ring.inverse (oddDen C:_)
  let P:AlgebraWord f (w.eval v) (ell.eval v):=∏Q∈Finset.univ.erase O,deltaUnit T Q z
  let m1:=rows 0 mem ((denominator w ell e L center table_ cap).rows v)
  have den:=denominator_value w ell e L center table_ cap v f hm degree ed C power cv mem ht tc
  have old1 (j:ℕ) (hj:j<cap.eval v+1):m1 j=mem j:=den.1 j (by omega)
  have z1:=PermissionJetRingRegisters.unchanged f hm degree z old1 ha az
  have table1:=table_keep _ mem m1 old1 ht tc
  let m2:=rows 0 m1 ((product w ell e L t excluded a table_ (offsetT w ell e cap 2)).rows v)
  have prod:=product_value w ell e L t excluded a table_ (offsetT w ell e cap 2)
    v f hm degree ed T O power tv ov m1 z
    (by rw [capv];unfold c;omega) (by rw [capv];unfold c;omega) z1 table1
  dsimp only at prod
  rw [capv] at prod
  have D1:rep f hm degree m1 (b 1) D:=by simpa only [b,Nat.one_mul] using den.2
  have D2:=PermissionJetRingRegisters.unchanged f hm degree D
    (fun j hj=>prod.1 j (by omega)) (by unfold b c;omega : b 1+S≤c 2+1) D1
  have old2 (j:ℕ) (hj:j<cap.eval v+1):m2 j=mem j:=
    (prod.1 j (by unfold c;omega)).trans (old1 j hj)
  let m3:=rows 0 m2 ((NativeDyadic.coefficients w ell e L t excluded (bankT w ell e cap 3) (offsetT w ell e cap 5)).rows v)
  have coeff:=NativeDyadic.computed w ell e L t excluded (bankT w ell e cap 3) (offsetT w ell e cap 5)
    v f hm degree ed T O power tv ov m2 (by rw [bv,capv];unfold b c;omega)
  dsimp only at coeff
  rw [bv,capv] at coeff
  have before (j:ℕ) (hj:j<b 3):m3 j=m2 j:=coeff.1 j (by unfold b c at *;omega) (Or.inl hj)
  have D3:=PermissionJetRingRegisters.unchanged f hm degree D before (by unfold b;omega : b 1+S≤b 3) D2
  have P3:=PermissionJetRingRegisters.unchanged f hm degree P before (by unfold b;omega : b 2+S≤b 3) prod.2
  have slope3:rep f hm degree m3 (b 4) (slope T O:AlgebraWord f (w.eval v) (ell.eval v)):=by
    have eq_:b 3+S=b 4:=by unfold b;omega
    rw [←eq_]
    exact coeff.2.2
  have old3 (j:ℕ) (hj:j<cap.eval v+1):m3 j=mem j:=
    (before j (by unfold b;omega)).trans (old2 j hj)
  have table3:=table_keep _ mem m3 old3 ht tc
  let m4:=rows 0 m3 (NativeJetStore.product (w.eval v) (ell.eval v) (r+1) (b 1) (b 4) (table_.eval v) (b 4) (c 5))
  have normal:=NativeJetStore.product_value f hm degree m3 (b 1) (b 4) (table_.eval v) (b 4) (c 5)
    D (slope T O:AlgebraWord f (w.eval v) (ell.eval v))
    ⟨by change b 1+S≤c 5+1;unfold b c;omega,
      by change b 4+S≤c 5+1;unfold b c;omega,by unfold c;omega⟩
    (by unfold b c;omega) D3 slope3 table3
  have P4:=NativeJetStore.keep f hm degree P normal.1 (by unfold b c;omega : b 2+S≤c 5+1)
    (Or.inl (by unfold b;omega)) P3
  have old4 (j:ℕ) (hj:j<cap.eval v+1):m4 j=mem j:=
    (normal.1 j (by unfold c;omega) (Or.inl (by unfold b;omega))).trans (old3 j hj)
  have table4:=table_keep _ mem m4 old4 ht tc
  have final_:=NativeJetStore.product_value f hm degree m4 (b 4) (b 2) (table_.eval v) (b 2) (c 5)
    (D*(slope T O:AlgebraWord f (w.eval v) (ell.eval v))) P
    ⟨by change b 4+S≤c 5+1;unfold b c;omega,
      by change b 2+S≤c 5+1;unfold b c;omega,by unfold c;omega⟩
    (by unfold b c;omega) normal.2 P4 table4
  dsimp only;simp only [probeCode,Family.rows,rows_append,NativeJetStore.product_rows,bv,capv,ed]
  refine ⟨?_,?_⟩
  · intro j hj
    exact (final_.1 j (by unfold c;omega) (Or.inl (by unfold b;omega))).trans (old4 j (by omega))
  · exact final_.2

#print axioms probe_value
end Paper7.NativeCauchyMachine
