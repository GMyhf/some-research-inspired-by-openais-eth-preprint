import Paper7.NativeCauchyFactor

/-! One public grid index updates the original Cauchy product by
its true normalized affine factor, omitting exactly the designated
factor. The source argument and structure table remain intact. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def step (w ell e L t excluded a table cap q:Term k):Family k:=
  let acc:=firstT cap;let tmp:=slopeT w ell e cap;let work:=workT w ell e cap
  .branch q excluded .empty
    (.seq (factor w ell e L t q a table tmp work)
      (NativeJetStore.productT w ell e acc tmp table acc work))

theorem step_value (w ell e L t excluded a table_ cap q:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r W H:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1) (ww:w.eval v=W) (hh:ell.eval v=H)
    {p:ℕ} (T O Q:Word p) (power:L.eval v=2^p)
    (tv:t.eval v=T.val) (ov:excluded.eval v=O.val) (qv:q.eval v=Q.val)
    (mem:ℤ→Bool) (x z:AlgebraWord f W H)
    (ha:a.eval v+NativeJetStore.size W H (r+1)≤cap.eval v+1)
    (ht:table_.eval v+W*((r+1)*(r+1)*(r+1))≤cap.eval v+1)
    (az:rep f hm degree mem (a.eval v) z)
    (tc:tableHolds mem (r+1) (table_.eval v) (PermissionJetRingRegisters.table (n:=r) f W))
    (current:rep f hm degree mem (cap.eval v+1) x):
    let out:=rows 0 mem ((step w ell e L t excluded a table_ cap q).rows v)
    (∀j:ℕ,j≤cap.eval v → out j=mem j) ∧
    rep f hm degree out (cap.eval v+1) (x*(if Q=O then 1 else deltaUnit T Q z)):=by
  subst W;subst H
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  let acc:=cap.eval v+1;let tmp:=acc+S;let work:=cap.eval v+2*S
  have av:(firstT cap).eval v=acc:=rfl
  have pv:(slopeT w ell e cap).eval v=tmp:=by
    simp only [slopeT,firstT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  have bv:(workT w ell e cap).eval v=work:=by
    simp only [workT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  by_cases same:Q=O
  · have equality:q.eval v=excluded.eval v:=by rw [qv,ov,same]
    dsimp only;rw [step,Family.rows,if_pos equality]
    simp only [Family.rows,rows,if_pos same,mul_one]
    exact ⟨fun _ _=>by trivial,current⟩
  · have different:q.eval v≠excluded.eval v:=by
      intro equality;apply same;exact ZMod.val_injective (2^p) (qv.symm.trans (equality.trans ov))
    let m0:=rows 0 mem ((factor w ell e L t q a table_ (slopeT w ell e cap) (workT w ell e cap)).rows v)
    have first:=factor_value w ell e L t q a table_ (slopeT w ell e cap) (workT w ell e cap)
      v f hm degree ed T Q power tv qv mem z
      (by rw [bv];unfold work;omega) (by rw [bv];unfold work;omega)
      (by rw [pv,bv];unfold tmp acc work;omega) az tc
    dsimp only at first
    rw [pv,bv] at first
    have old (j:ℕ) (hj:j<cap.eval v+1):m0 j=mem j:=
      first.1 j (by unfold work;omega) (Or.inl (by unfold tmp acc;omega))
    have live:=NativeJetStore.keep f hm degree x first.1 (by unfold acc work;omega : acc+S≤work+1)
      (Or.inl le_rfl) current
    have tab:=table_keep _ mem m0 old ht tc
    have second:=NativeJetStore.product_value f hm degree m0 acc tmp (table_.eval v) acc work x (deltaUnit T Q z)
      ⟨by change acc+S≤work+1;unfold acc work;omega,
        by change tmp+S≤work+1;unfold tmp acc work;omega,by unfold work;omega⟩
      (by unfold acc work;omega) live first.2 tab
    dsimp only;rw [step,Family.rows,if_neg different]
    simp only [Family.rows,rows_append,NativeJetStore.product_rows,av,pv,bv,ed,if_neg same]
    refine ⟨?_,second.2⟩
    intro j hj
    exact (second.1 j (by unfold work;omega) (Or.inl (by unfold acc;omega))).trans (old j (by omega))

#print axioms step_value
end Paper7.NativeCauchyMachine
