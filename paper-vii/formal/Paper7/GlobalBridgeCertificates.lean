import Paper7.GlobalBridgeIntegral
import Paper7.AlgebraFractionalSeparator
import Mathlib.NumberTheory.Padics.PadicVal.Defs

/-! An exact integer ideal identity gives a certificate at every
prime power. An integer border separator evaluates at actual p-adic
gate parameters, even when only the output coordinates are integral. -/
noncomputable section
namespace Paper7.GlobalBridge.Certificates
open MvPolynomial NativeTopology EuclideanCuts Integral
open scoped Classical BigOperators

variable {I J:Type}
def ideal (F:J→MvPolynomial I ℤ):Ideal (MvPolynomial I ℤ):=Ideal.span (Set.range F)
def rat (f:MvPolynomial I ℤ):MvPolynomial I ℚ:=map (Int.castRingHom ℚ) f

theorem denominators (F:J→MvPolynomial I ℤ) (x:MvPolynomial I ℚ)
    (hx:x∈Ideal.span (Set.range (rat∘F))):
    ∃a∈ideal F,∃b:ℤ,b≠0 ∧ rat a=C (b:ℚ)*x:=by
  induction hx using Submodule.span_induction with
  | mem p hp=>
    obtain ⟨j,rfl⟩:=hp
    exact ⟨F j,Ideal.subset_span (Set.mem_range_self j),1,one_ne_zero,by simp⟩
  | zero=>exact ⟨0,Ideal.zero_mem _,1,one_ne_zero,by simp [rat]⟩
  | add x y _ _ hx hy=>
    obtain ⟨a,ha,b,hb,eq⟩:=hx;obtain ⟨c,hc,d,hd,en⟩:=hy
    refine ⟨C d*a+C b*c,(ideal F).add_mem ((ideal F).mul_mem_left _ ha) ((ideal F).mul_mem_left _ hc),
      b*d,mul_ne_zero hb hd,?_⟩
    simp only [rat,map_add,map_mul,map_C,Int.cast_mul] at *
    rw [eq,en];change C (d:ℚ)*(C (b:ℚ)*x)+C (b:ℚ)*(C (d:ℚ)*y)=_;ring
  | smul r x _ hx=>
    obtain ⟨a,ha,b,hb,eq⟩:=hx;obtain ⟨c,d,hd,en⟩:=integral_multiple r
    refine ⟨c*a,(ideal F).mul_mem_left _ ha,d*b,mul_ne_zero hd hb,?_⟩
    simp only [rat,map_mul,Int.cast_mul,smul_eq_mul] at *
    rw [eq,en];ring

theorem identity [Fintype I] (F:J→MvPolynomial I ℤ)
    (no:¬∃y:I→AlgebraicClosure ℚ,Solves F y):∃A:ℤ,A≠0 ∧ C A∈ideal F:=by
  let M:Ideal (MvPolynomial I ℚ):=Ideal.span (Set.range (rat∘F))
  have top:M=⊤:=by
    by_contra proper
    obtain ⟨L,max_,hL⟩:=Ideal.exists_le_maximal M proper
    obtain ⟨t,ht⟩:=eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) max_
    apply no;refine ⟨t,fun j=>?_⟩
    have member:=hL (Ideal.subset_span (Set.mem_range_self (f:=rat∘F) j):rat (F j)∈M)
    rw [ht] at member
    have h:aeval t (rat (F j))=0:=(mem_vanishingIdeal_singleton_iff ..).mp member
    simpa [rat,at_,aeval_def,eval₂_map] using h
  obtain ⟨a,ha,b,hb,e⟩:=denominators F 1 (show 1∈M by rw [top];trivial)
  have eq:a=C b:=by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α:=ℚ))
    simpa [rat] using e
  exact ⟨b,hb,eq ▸ ha⟩

theorem finite_identity [Fintype I] [Fintype J] (F:J→MvPolynomial I ℤ)
    (no:¬∃y:I→AlgebraicClosure ℚ,Solves F y):
    ∃(a:ℤ) (g:J→MvPolynomial I ℤ),a≠0 ∧ C a=∑j,g j*F j:=by
  obtain ⟨a,ha,h⟩:=identity F no
  obtain ⟨g,e⟩:=Ideal.mem_span_range_iff_exists_fun.mp h
  exact ⟨a,g,ha,e.symm⟩

theorem divides (F:J→MvPolynomial I ℤ) (a:ℤ) (cert:C a∈ideal F) (n:ℕ) (x:I→ZMod n)
    (ok:Solves F x):(n:ℤ)∣a:=by
  let ev:=eval₂Hom (Int.castRingHom (ZMod n)) x
  have ker:ideal F≤RingHom.ker ev:=by apply Ideal.span_le.mpr;rintro _ ⟨j,rfl⟩;exact ok j
  have h:=ker cert;change ev (C a)=0 at h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simpa only [ev,eval₂Hom_C] using h

theorem all_topologies [Fintype I] {T:Type} [Fintype T] (F:T→J→MvPolynomial I ℤ)
    (no:∀t,¬∃y:I→AlgebraicClosure ℚ,Solves (F t) y):
    ∃A:ℤ,A≠0 ∧ ∀(n:ℕ) (t:T) (x:I→ZMod n),Solves (F t) x→(n:ℤ)∣A:=by
  choose a nz cert using fun t=>identity (F t) (no t)
  refine ⟨∏t,a t,Finset.prod_ne_zero_iff.mpr (fun t _=>nz t),fun n t x yes=>?_⟩
  exact dvd_trans (divides (F t) (a t) (cert t) n x yes) (Finset.dvd_prod_of_mem _ (Finset.mem_univ t))

def separates {m bound:ℕ} (u:J→Fin m→₀ℕ) (z:J→ℤ) (E:MvPolynomial J ℤ):Prop:=
  eval z E≠0 ∧ ∀y∈coordinateOutputs ℂ m bound u,aeval y E=0

theorem many_primes {m bound:ℕ} (u:J→Fin m→₀ℕ) (z:J→ℤ) (E:MvPolynomial J ℤ)
    (sep:separates (bound:=bound) u z E) (p k:ℕ) [Fact p.Prime] (v:J→ℤ_[p])
    (got:(fun j=>(v j:ℚ_[p]))∈coordinateOutputs ℚ_[p] m bound u)
    (same:∀j,PadicInt.toZModPow k (v j)=(z j:ZMod (p^k))):((p:ℤ)^k)∣eval z E:=by
  have h:=RadixGrid.FractionalTop.transfer u E sep.2 _ got
  have zero:at_ v E=0:=by
    apply (show Function.Injective (PadicInt.Coe.ringHom (p:=p)) from Subtype.val_injective)
    rw [natural,map_zero];exact h
  have comp:(PadicInt.toZModPow k)∘v=(Int.castRingHom (ZMod (p^k)))∘z:=funext same
  have eq:=natural (PadicInt.toZModPow k) v E
  rw [zero,map_zero,comp,←natural] at eq
  have h':((eval z E:ℤ):ZMod (p^k))=0:=eq.symm
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h'

def values {m bound:ℕ} (u:J→Fin m→₀ℕ) (z:J→ℤ) (d:ℕ):Prop:=
  ∃E,separates (bound:=bound) u z E ∧ padicValInt 2 (eval z E)=d
theorem exist_value {m bound:ℕ} (u:J→Fin m→₀ℕ) (z:J→ℤ)
    (out:¬Border (coordinateOutputs ℂ m bound u) (fun j=>(z j:ℂ))):∃d,values (bound:=bound) u z d:=by
  obtain ⟨E,ne,van⟩:=integer_separator u z out
  exact ⟨_,E,⟨ne,van⟩,rfl⟩
def delta {m bound:ℕ} (u:J→Fin m→₀ℕ) (z:J→ℤ)
    (out:¬Border (coordinateOutputs ℂ m bound u) (fun j=>(z j:ℂ))):ℕ:=Nat.find (exist_value u z out)

theorem threshold {m bound:ℕ} (u:J→Fin m→₀ℕ) (z:J→ℤ)
    (out:¬Border (coordinateOutputs ℂ m bound u) (fun j=>(z j:ℂ))) (k:ℕ) (v:J→ℤ_[2])
    (got:(fun j=>(v j:ℚ_[2]))∈coordinateOutputs ℚ_[2] m bound u)
    (same:∀j,PadicInt.toZModPow k (v j)=(z j:ZMod (2^k))):k≤delta u z out:=by
  obtain ⟨E,sep,hE⟩:=Nat.find_spec (exist_value u z out)
  change k≤Nat.find _;rw [←hE]
  apply (padicValNat_dvd_iff_le (p:=2) (Int.natAbs_ne_zero.mpr sep.1)).mp
  simpa using Int.natAbs_dvd_natAbs.mpr (many_primes u z E sep 2 k v got same)
end Paper7.GlobalBridge.Certificates
#print axioms Paper7.GlobalBridge.Certificates.finite_identity
#print axioms Paper7.GlobalBridge.Certificates.threshold
#print axioms Paper7.GlobalBridge.Certificates.all_topologies
