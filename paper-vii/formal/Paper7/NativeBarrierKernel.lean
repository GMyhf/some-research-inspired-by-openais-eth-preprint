import Paper7.NativeBarrierOmegaExpression
import Paper7.NativePublicGeometry
import Paper7.NativeCauchyStored

namespace Paper7.NativeBarrierKernel
open NativeBinary NativeCauchy NativePackets WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def endpoint (a:ℕ) (uv:Bool×Bool):Word (a+1):=((2^a+uv.2.toNat-uv.1.toNat:ℕ):Word (a+1))
noncomputable def coefficient {R:Type} [CommRing R] {a:ℕ} (t:Word (a+1)) (z:R) (uv:Bool×Bool):R:=
  probe R (origin a) t (endpoint a uv) z

theorem endpoint_value (a:ℕ) (pos:0<a) (uv:Bool×Bool):
    (endpoint a uv).val=2^a+uv.2.toNat-uv.1.toNat:=by
  rw [endpoint,ZMod.val_natCast,Nat.mod_eq_of_lt]
  have h:1<2^a:=Nat.one_lt_two_pow (by omega)
  rw [pow_succ]
  rcases uv with ⟨u,v⟩
  cases u <;>cases v <;>simp only [Bool.toNat_false,Bool.toNat_true] <;>omega

theorem original {I R:Type} [Fintype I] [CommRing R] {k r c:ℕ}
    (γ:SourceSeats.Word (k+1) r) (copies:I↪Fin c) (switch:I→Bool) (T:(I→Bool)→R)
    (t:Word (k+2)) (z:R) (i:I) (uv:Bool×Bool):
    weights (NativeBarrierHost.packing γ copies switch T).P t z
      (NativeBarrierHost.packetIndex γ copies i) (NativeBarrierSeats.slot k uv.1) (NativeBarrierSeats.slot k uv.2)=
      coefficient t z uv:=rfl

theorem omega {I R:Type} [Fintype I] [CommRing R] {k r c:ℕ}
    (γ:SourceSeats.Word (k+1) r) (copies:I↪Fin c) (switch:I→Bool) (T:(I→Bool)→R)
    (t:Word (k+2)) (z:R) (i:I) (x:Bool):
    NativeBarrierHost.omegaWeight γ copies switch T
      (weights (NativeBarrierHost.packing γ copies switch T).P t z) i x=
      NativeBarrierOmega.formula (coefficient t z) (switch i) x:=by
  rw [NativeBarrierOmega.original]
  rfl

def single (w ell e L t z tableAt dest:Term k) (uv:Bool×Bool):Family k:=
  NativeCauchyMachine.stored w ell e ((Term.constant 2).times L) L t
    ((L.plus (.constant uv.2.toNat)).minus (.constant uv.1.toNat)) z tableAt dest
    (dest.plus (NativeJetStore.sizeT w ell e))

theorem single_value (w ell e L t z tableAt dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    {a:ℕ} (positive:0<a) (T:Word (a+1)) (power:L.eval v=2^a) (tv:t.eval v=T.val)
    (m:ℤ→Bool) (ζ:AlgebraWord f (w.eval v) (ell.eval v)) (uv:Bool×Bool)
    (dataFit:z.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤dest.eval v)
    (tableFit:tableAt.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤dest.eval v)
    (arg:rep f hm degree m (z.eval v) ζ)
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (w.eval v))):
    let out:=rows 0 m ((single w ell e L t z tableAt dest uv).rows v)
    (∀j:ℕ,j < dest.eval v → out j=m j) ∧ rep f hm degree out (dest.eval v) (coefficient T ζ uv):=by
  let cap:=dest.plus (NativeJetStore.sizeT w ell e)
  have capval:cap.eval v=dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1):=by
    simp only [cap,Term.plus,Term.eval,Bin.eval,NativeJetExpression.size_value,ed]
  have pow:((Term.constant 2).times L).eval v=2^(a+1):=by
    rw [Term.times_value,power,pow_succ];change 2*2^a=2^a*2;omega
  have endpoint_:((L.plus (.constant uv.2.toNat)).minus (.constant uv.1.toNat)).eval v=(endpoint a uv).val:=by
    rw [endpoint_value a positive]
    simp only [Term.minus,Term.plus,Term.eval,Bin.eval,power]
  have given:=NativeCauchyMachine.stored_value w ell e ((Term.constant 2).times L) L t
    ((L.plus (.constant uv.2.toNat)).minus (.constant uv.1.toNat)) z tableAt dest cap v f hm degree ed
    (origin a) T (endpoint a uv) pow (power.trans (NativePublicGeometry.origin_value a).symm) tv endpoint_ m ζ
    (by rw [capval];omega) (by rw [capval];omega) (by rw [capval];omega) arg tc
  exact ⟨fun j hj=>given.1 j (by rw [capval];omega) (Or.inl hj),given.2⟩

end Paper7.NativeBarrierKernel
#print axioms Paper7.NativeBarrierKernel.omega
#print axioms Paper7.NativeBarrierKernel.single_value
