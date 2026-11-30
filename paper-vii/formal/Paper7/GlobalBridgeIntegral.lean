import Paper7.AlgebraPadicCompact
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The actual integral equations admit a single integral 2-adic point
and an algebraic-number point after arbitrary incompatible finite-ring
solutions at unbounded precisions and finitely many topologies. -/
noncomputable section
namespace Paper7.GlobalBridge.Integral
open MvPolynomial Filter Set
open scoped Topology Classical

def at_ {I R:Type} [CommRing R] (x:I→R) (P:MvPolynomial I ℤ):R:=eval₂ (Int.castRingHom R) x P
def Solves {I J R:Type} [CommRing R] (P:J→MvPolynomial I ℤ) (x:I→R):Prop:=∀j,at_ x (P j)=0

theorem natural {I R S:Type} [CommRing R] [CommRing S] (f:R→+*S) (x:I→R) (P:MvPolynomial I ℤ):
    f (at_ x P)=at_ (f∘x) P:=by
  induction P using MvPolynomial.induction_on with
  | C i=>unfold at_;rw [eval₂_C,eval₂_C];exact map_intCast f i
  | add p q hp hq=>simpa [at_,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p i hp=>simpa [at_,map_mul] using congrArg (fun a=>a*f (x i)) hp

theorem continuity {I:Type} (P:MvPolynomial I ℤ):Continuous (fun x:I→ℤ_[2]=>at_ x P):=by
  induction P using MvPolynomial.induction_on with
  | C i=>simp only [at_,eval₂_C];exact (continuous_const:Continuous (fun _:I→ℤ_[2]=>(i:ℤ_[2])))
  | add P Q hp hq=>simpa [at_,map_add] using hp.add hq
  | mul_X P i hp=>simpa [at_,map_mul] using hp.mul (continuous_apply i)

theorem lifted {I J:Type} (P:J→MvPolynomial I ℤ) (k:ℕ) (x:I→ZMod (2^k)) (h:Solves P x):
    ∃v:I→ℤ,∀j,(2:ℤ)^k∣at_ v (P j):=by
  let v:=fun i=>(x i).val
  refine ⟨fun i=>(v i:ℤ),fun j=>?_⟩
  rw [←Nat.cast_ofNat,←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  have eq:((Int.castRingHom (ZMod (2^k)))∘(fun i=>(v i:ℤ)))=x:=by funext i;simp [v]
  exact (natural (Int.castRingHom (ZMod (2^k))) (fun i=>(v i:ℤ)) (P j)).trans (eq ▸ h j)

theorem limit {I J:Type} [Fintype I] (P:J→MvPolynomial I ℤ)
    (approx:∀k:ℕ,∃v:I→ℤ,∀j,(2:ℤ)^k∣at_ v (P j)):∃x:I→ℤ_[2],Solves P x:=by
  choose v good using approx
  let seq:=fun k i=>(v k i:ℤ_[2])
  obtain ⟨t,f,hf,ht⟩:=CompactSpace.tendsto_subseq seq
  refine ⟨t,fun j=>?_⟩
  have value:=((continuity (P j)).tendsto t).comp ht
  have decay: Tendsto (fun l:ℕ=>(1/2:ℝ)^(f l)) atTop (𝓝 0):=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hf.tendsto_atTop
  have bounded (k:ℕ):‖at_ (seq k) (P j)‖≤(1/2:ℝ)^k:=by
    have z:at_ (seq k) (P j)=((at_ (v k) (P j):ℤ):ℤ_[2]):=(natural (Int.castRingHom ℤ_[2]) (v k) (P j)).symm
    rw [z]
    have norm:=PadicInt.norm_int_le_pow_iff_dvd (p:=2) (k:=at_ (v k) (P j)) (n:=k) |>.mpr (good k j)
    simpa [one_div,zpow_neg] using norm
  have zero:Tendsto (fun k=>at_ (seq (f k)) (P j)) atTop (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero];exact squeeze_zero (fun _=>norm_nonneg _) (fun k=>bounded (f k)) decay
  exact tendsto_nhds_unique value zero

theorem algebraic {I J:Type} [Fintype I] (P:J→MvPolynomial I ℤ) (x:I→ℤ_[2]) (h:Solves P x):
    ∃y:I→AlgebraicClosure ℚ,Solves P y:=by
  let rational:=fun j=>map (Int.castRingHom ℚ) (P j)
  let A:=(Ideal.span (Set.range rational):Ideal (MvPolynomial I ℚ))
  let e:MvPolynomial I ℚ→ₐ[ℚ] ℚ_[2]:=aeval (fun i=>(x i:ℚ_[2]))
  have push (j:J):e (rational j)=0:=by
    have eq:=natural (PadicInt.Coe.ringHom (p:=2)) x (P j)
    rw [h j,map_zero] at eq
    simpa [e,rational,aeval_def,at_,eval₂_map] using eq.symm
  have cap:A≤RingHom.ker e.toRingHom:=by apply Ideal.span_le.mpr;rintro _ ⟨j,rfl⟩;exact push j
  have pr:A≠⊤:=by
    intro ht;have contra:=cap (show 1∈A by rw [ht];trivial)
    change e 1=0 at contra;rw [map_one] at contra;exact one_ne_zero contra
  obtain ⟨M,hm,hM⟩:=Ideal.exists_le_maximal A pr
  obtain ⟨y,hy⟩:=eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hm
  refine ⟨y,fun j=>?_⟩
  have hj:=hM (Ideal.subset_span (Set.mem_range_self j):rational j∈A)
  rw [hy] at hj
  have val_:=(mem_vanishingIdeal_singleton_iff y (rational j)).mp hj
  simpa [rational,at_,aeval_def,eval₂_map] using val_

theorem cofinal {T J:Type} [Finite T] (I:T→Type) [∀t,Fintype (I t)] (P:(t:T)→J→MvPolynomial (I t) ℤ)
    (supply:∀k:ℕ,∃q≥k,∃t,∃x:I t→ZMod (2^q),Solves (P t) x):
    ∃t,(∃x:I t→ℤ_[2],Solves (P t) x) ∧ (∃y:I t→AlgebraicClosure ℚ,Solves (P t) y):=by
  let good:=fun t k=>∃v:I t→ℤ,∀j,(2:ℤ)^k∣at_ v (P t j)
  have lower (t:T) (k q:ℕ) (h:k≤q) (hh:good t q):good t k:=by
    obtain ⟨v,hv⟩:=hh;exact ⟨v,fun j=>dvd_trans (pow_dvd_pow 2 h) (hv j)⟩
  obtain ⟨t,ok⟩:=NativeCompact.fixed_topology good lower (by
    intro k;obtain ⟨q,hq,t,x,sol⟩:=supply k
    exact ⟨t,lower t k q hq (lifted (P t) q x sol)⟩)
  obtain ⟨x,hx⟩:=limit (P t) ok;exact ⟨t,⟨x,hx⟩,algebraic (P t) x hx⟩
end Paper7.GlobalBridge.Integral
#print axioms Paper7.GlobalBridge.Integral.cofinal
