import Paper7.NativeCauchyGridProduct
import Paper7.NativeJetOddInverse

/-! The original odd denominator and its inverse are computed from
the public center: construct zero, multiply the original normalized
factors at zero, and execute Newton on that actual resulting array. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial BigOperators

theorem zero_product {p:ℕ} {R:Type} [CommRing R] (C:Word p):
    (∏Q∈Finset.univ.erase C,deltaUnit C Q (0:R))=(oddDen C:R):=by
  simp only [deltaUnit,mul_zero,add_zero,oddDen,Int.cast_prod]

theorem odd_cast {R:Type} [CommRing R] (z:ℤ) (odd_:Odd z):(2:R)∣1-(z:R):=by
  obtain ⟨a,ha⟩:=odd_
  refine ⟨-(a:R),?_⟩
  rw [ha]
  push_cast
  ring

def denominatorBaseT (w ell e cap:Term k):Term k:=firstT (initialCap w ell e cap)
def denominator (w ell e L center table cap:Term k):Family k:=
  let z:=firstT cap;let c:=initialCap w ell e cap;let d:=denominatorBaseT w ell e cap
  .seq (.seq (NativePublicJet.store w ell e L (.constant 0) z c)
    (product w ell e L center center z table c))
      (NativeJetOddInverse.codeT w ell e d table d (workT w ell e cap))

theorem denominator_value (w ell e L center table_ cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    {p:ℕ} (C:Word p) (power:L.eval v=2^p) (cv:center.eval v=C.val)
    (mem:ℤ→Bool)
    (ht:table_.eval v+w.eval v*((r+1)*(r+1)*(r+1))≤cap.eval v+1)
    (tc:tableHolds mem (r+1) (table_.eval v) (PermissionJetRingRegisters.table (n:=r) f (w.eval v))):
    let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
    let out:=rows 0 mem ((denominator w ell e L center table_ cap).rows v)
    (∀j:ℕ,j≤cap.eval v → out j=mem j) ∧
    rep f hm degree out (cap.eval v+S+1)
      (Ring.inverse (oddDen C:AlgebraWord f (w.eval v) (ell.eval v))):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  let z:=cap.eval v+1;let c:=cap.eval v+S;let d:=c+1;let work:=cap.eval v+2*S
  have zv:(firstT cap).eval v=z:=rfl
  have capv:(initialCap w ell e cap).eval v=c:=by
    simp only [initialCap,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  have dv:(denominatorBaseT w ell e cap).eval v=d:=by
    simp only [denominatorBaseT,firstT,Term.plus,Term.eval,Bin.eval,capv];rfl
  have workv:(workT w ell e cap).eval v=work:=by
    simp only [workT,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,ed];rfl
  let m0:=rows 0 mem ((NativePublicJet.store w ell e L (.constant 0) (firstT cap) (initialCap w ell e cap)).rows v)
  have init:=NativePublicJet.stored w ell e L (.constant 0) (firstT cap) (initialCap w ell e cap)
    v f hm degree ed mem (by simp only [Term.eval];exact Nat.two_pow_pos _) (by rw [zv,capv];unfold z c;omega)
  dsimp only at init
  rw [zv,capv] at init
  have old0 (j:ℕ) (hj:j<cap.eval v+1):m0 j=mem j:=
    init.1 j (by unfold c;omega) (Or.inl hj)
  have zero:rep f hm degree m0 z (0:AlgebraWord f (w.eval v) (ell.eval v)):=by
    simpa only [Term.eval,Nat.cast_zero] using init.2
  have tab0:=table_keep _ mem m0 old0 ht tc
  let m1:=rows 0 m0 ((product w ell e L center center (firstT cap) table_ (initialCap w ell e cap)).rows v)
  have multiplied:=product_value w ell e L center center (firstT cap) table_ (initialCap w ell e cap)
    v f hm degree ed C C power cv cv m0 (0:AlgebraWord f (w.eval v) (ell.eval v))
    (by rw [zv,capv];unfold z c;omega) (by rw [capv];unfold c;omega) zero tab0
  dsimp only at multiplied
  rw [capv,zero_product] at multiplied
  have old1 (j:ℕ) (hj:j<cap.eval v+1):m1 j=mem j:=
    (multiplied.1 j (by unfold c;omega)).trans (old0 j hj)
  have tab1:=table_keep _ mem m1 old1 ht tc
  have inverse:=NativeJetOddInverse.inverted f hm degree m1 d (table_.eval v) d work
    (oddDen C:AlgebraWord f (w.eval v) (ell.eval v))
    (by unfold d c work;omega) (by unfold work;omega) (by unfold d c work;omega)
    multiplied.2 tab1 (odd_cast _ (denominator_odd_part C))
  dsimp only;simp only [denominator,Family.rows,rows_append,NativeJetOddInverse.printed,dv,workv,ed]
  refine ⟨?_,inverse.2⟩
  intro j hj
  exact (inverse.1 j (by unfold work;omega) (Or.inl (by unfold d c;omega))).trans (old1 j (by omega))

#print axioms denominator_value
end Paper7.NativeCauchyMachine
