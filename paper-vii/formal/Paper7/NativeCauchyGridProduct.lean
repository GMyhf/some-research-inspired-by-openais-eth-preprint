import Paper7.NativeCauchyProductLoop

/-! One fixed uniform program generates its own unit, visits every
original dyadic grid point once, and returns the complete original
product with exactly one omitted factor. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial BigOperators

def wordEquiv (p:ℕ):Fin (2^p)≃Word p where
  toFun i:=(i.val:Word p)
  invFun q:=⟨q.val,q.val_lt⟩
  left_inv i:=Fin.ext (by simp only [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
  right_inv q:=ZMod.natCast_zmod_val q

theorem complete_product {p:ℕ} {R:Type} [CommRing R] (T O:Word p) (z:R):
    accumulated T O z (2^p)=∏Q∈Finset.univ.erase O,deltaUnit T Q z:=by
  classical
  rw [accumulated,←Fin.prod_univ_eq_prod_range]
  have transport: (∏i:Fin (2^p),if (i.val:Word p)=O then 1 else deltaUnit T (i.val:Word p) z)=
      ∏Q:Word p,if Q=O then 1 else deltaUnit T Q z:=
    (wordEquiv p).prod_comp (fun Q=>if Q=O then 1 else deltaUnit T Q z)
  rw [transport]
  calc
    _=∏Q∈Finset.univ.erase O,if Q=O then 1 else deltaUnit T Q z:=
      (Finset.prod_erase Finset.univ (f:=fun Q:Word p=>if Q=O then (1:R) else deltaUnit T Q z)
        (a:=O) (by simp)).symm
    _=∏Q∈Finset.univ.erase O,deltaUnit T Q z:=by
      apply Finset.prod_congr rfl
      intro Q hQ
      exact if_neg (Finset.mem_erase.mp hQ).1

def initialCap (w ell e cap:Term k):Term k:=cap.plus (NativeJetStore.sizeT w ell e)
def prepareUnit (w ell e L cap:Term k):Family k:=
  NativePublicJet.store w ell e L (.constant 1) (firstT cap) (initialCap w ell e cap)
def product (w ell e L t excluded a table cap:Term k):Family k:=
  .seq (prepareUnit w ell e L cap) (.each L (body w ell e L t excluded a table cap))

theorem product_value (w ell e L t excluded a table_ cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    {p:ℕ} (T O:Word p) (power:L.eval v=2^p) (tv:t.eval v=T.val) (ov:excluded.eval v=O.val)
    (mem:ℤ→Bool) (z:AlgebraWord f (w.eval v) (ell.eval v))
    (ha:a.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1)
    (ht:table_.eval v+w.eval v*((r+1)*(r+1)*(r+1))≤cap.eval v+1)
    (az:rep f hm degree mem (a.eval v) z)
    (tc:tableHolds mem (r+1) (table_.eval v) (PermissionJetRingRegisters.table (n:=r) f (w.eval v))):
    let out:=rows 0 mem ((product w ell e L t excluded a table_ cap).rows v)
    (∀j:ℕ,j≤cap.eval v → out j=mem j) ∧
    rep f hm degree out (cap.eval v+1) (∏Q∈Finset.univ.erase O,deltaUnit T Q z):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  have av:(firstT cap).eval v=cap.eval v+1:=rfl
  have cv:(initialCap w ell e cap).eval v=cap.eval v+S:=by
    simp only [initialCap,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  have big:L.eval v+1<2^(L.eval v+1):=Nat.lt_two_pow_self
  have positive:0<L.eval v:=by rw [power];exact Nat.two_pow_pos _
  let mid:=rows 0 mem ((prepareUnit w ell e L cap).rows v)
  have first:=NativePublicJet.stored w ell e L (.constant 1) (firstT cap) (initialCap w ell e cap)
    v f hm degree ed mem (by simp only [Term.eval];omega) (by rw [av,cv];omega)
  dsimp only at first
  rw [av,cv] at first
  have old (j:ℕ) (hj:j<cap.eval v+1):mid j=mem j:=
    first.1 j (by omega) (Or.inl hj)
  have zz:=PermissionJetRingRegisters.unchanged f hm degree z old ha az
  have tab:=table_keep _ mem mid old ht tc
  have unit:rep f hm degree mid (cap.eval v+1) (1:AlgebraWord f (w.eval v) (ell.eval v)):=by
    simpa only [Term.eval,Nat.cast_one] using first.2
  have loop_:=loop_value w ell e L t excluded a table_ cap v f hm degree ed T O power tv ov mid z ha ht zz tab unit
    (L.eval v) le_rfl
  dsimp only at loop_
  rw [power,complete_product] at loop_
  dsimp only;simp only [product,Family.rows,rows_append]
  change (∀j:ℕ,j≤cap.eval v → rows 0 mid (loopRows w ell e L t excluded a table_ cap v (L.eval v)) j=mem j) ∧ _
  rw [power]
  exact ⟨fun j hj=>(loop_.1 j hj).trans (old j (by omega)),loop_.2⟩

#print axioms complete_product
#print axioms product_value
end Paper7.NativeCauchyMachine
