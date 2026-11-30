import Paper7.NativeCauchyProbe

/-! The original geometric mode ratio is produced from the actual
affine factor, its actual Newton inverse, and the physically generated
public stride. No canceled denominator or stride digits are supplied. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

theorem factor_odd {p:ℕ} {R:Type} [CommRing R] (T O:Word p) (different:T≠O) (z:R):
    (2:R)∣1-deltaUnit T O z:=by
  have odd_:=odd_cast (R:=R) _ (oddGap_odd different)
  obtain ⟨u,hu⟩:=slope_even different
  have even_:(2:R)∣(slope T O:R)*z:=by
    refine ⟨(u:R)*z,?_⟩
    rw [hu,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  simpa only [deltaUnit,sub_add_eq_sub_sub] using dvd_sub odd_ even_

def ratioCode (w ell e L t excluded stride a table cap:Term k):Family k:=
  let x:=bankT w ell e cap 0;let s:=bankT w ell e cap 1;let c:=offsetT w ell e cap
  .seq (.seq (.seq
    (factor w ell e L t excluded a table x (c 1))
    (NativeJetOddInverse.codeT w ell e x table x (c 1)))
    (NativePublicJet.store w ell e stride stride s (c 2)))
    (NativeJetStore.productT w ell e s x table x (c 2))

theorem ratio_value (w ell e L t excluded stride a table_ cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    {p:ℕ} (T O:Word p) (different:T≠O) (power:L.eval v=2^p) (tv:t.eval v=T.val) (ov:excluded.eval v=O.val)
    (mem:ℤ→Bool) (z:AlgebraWord f (w.eval v) (ell.eval v))
    (ha:a.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1)
    (ht:table_.eval v+w.eval v*((r+1)*(r+1)*(r+1))≤cap.eval v+1)
    (az:rep f hm degree mem (a.eval v) z)
    (tc:tableHolds mem (r+1) (table_.eval v) (PermissionJetRingRegisters.table (n:=r) f (w.eval v))):
    let out:=rows 0 mem ((ratioCode w ell e L t excluded stride a table_ cap).rows v)
    (∀j:ℕ,j≤cap.eval v → out j=mem j) ∧
    rep f hm degree out (cap.eval v+1) (ratio T O (stride.eval v) z):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  let b:ℕ→ℕ:=fun j=>cap.eval v+j*S+1
  let c:ℕ→ℕ:=fun j=>cap.eval v+j*S
  have bv (j:ℕ):(bankT w ell e cap j).eval v=b j:=by
    simp only [bankT,firstT,offsetT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  have capv (j:ℕ):(offsetT w ell e cap j).eval v=c j:=by
    simp only [offsetT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  let x:AlgebraWord f (w.eval v) (ell.eval v):=deltaUnit T O z
  let m1:=rows 0 mem ((factor w ell e L t excluded a table_ (bankT w ell e cap 0) (offsetT w ell e cap 1)).rows v)
  have first:=factor_value w ell e L t excluded a table_ (bankT w ell e cap 0) (offsetT w ell e cap 1)
    v f hm degree ed T O power tv ov mem z
    (by rw [capv];unfold c;omega) (by rw [capv];unfold c;omega) (by rw [bv,capv];unfold b c;omega) az tc
  dsimp only at first
  rw [bv,capv] at first
  have old1 (j:ℕ) (hj:j<cap.eval v+1):m1 j=mem j:=
    first.1 j (by unfold c;omega) (Or.inl (by unfold b;omega))
  have table1:=table_keep _ mem m1 old1 ht tc
  let m2:=rows 0 m1 (NativeJetOddInverse.code (w.eval v) (ell.eval v) (r+1) (b 0) (table_.eval v) (b 0) (c 1))
  have inverse:=NativeJetOddInverse.inverted f hm degree m1 (b 0) (table_.eval v) (b 0) (c 1) x
    (by unfold b c;omega) (by unfold c;omega) (by unfold b c;omega) first.2 table1 (factor_odd T O different z)
  have old2 (j:ℕ) (hj:j<cap.eval v+1):m2 j=mem j:=
    (inverse.1 j (by unfold c;omega) (Or.inl (by unfold b;omega))).trans (old1 j hj)
  let m3:=rows 0 m2 ((NativePublicJet.store w ell e stride stride (bankT w ell e cap 1) (offsetT w ell e cap 2)).rows v)
  have big:stride.eval v+1<2^(stride.eval v+1):=Nat.lt_two_pow_self
  have scalar:=NativePublicJet.stored w ell e stride stride (bankT w ell e cap 1) (offsetT w ell e cap 2)
    v f hm degree ed m2 (by omega) (by rw [bv,capv];unfold b c;omega)
  dsimp only at scalar
  rw [bv,capv] at scalar
  have live:=NativeJetStore.keep f hm degree (Ring.inverse x) scalar.1 (by unfold b c;omega : b 0+S≤c 2+1)
    (Or.inl (by unfold b;omega)) inverse.2
  have old3 (j:ℕ) (hj:j<cap.eval v+1):m3 j=mem j:=
    (scalar.1 j (by unfold c;omega) (Or.inl (by unfold b;omega))).trans (old2 j hj)
  have table3:=table_keep _ mem m3 old3 ht tc
  have final_:=NativeJetStore.product_value f hm degree m3 (b 1) (b 0) (table_.eval v) (b 0) (c 2)
    (stride.eval v:AlgebraWord f (w.eval v) (ell.eval v)) (Ring.inverse x)
    ⟨by change b 1+S≤c 2+1;unfold b c;omega,
      by change b 0+S≤c 2+1;unfold b c;omega,by unfold c;omega⟩
    (by unfold b c;omega) scalar.2 live table3
  dsimp only;simp only [ratioCode,Family.rows,rows_append,NativeJetOddInverse.printed,NativeJetStore.product_rows,bv,capv,ed]
  refine ⟨?_,?_⟩
  · intro j hj
    exact (final_.1 j (by unfold c;omega) (Or.inl (by unfold b;omega))).trans (old3 j (by omega))
  · simpa only [m3,m2,m1,b,Nat.zero_mul,Nat.add_zero,ratio,x] using final_.2

#print axioms ratio_value
end Paper7.NativeCauchyMachine
