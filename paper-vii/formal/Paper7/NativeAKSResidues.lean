import Paper7.NativeAKSIntrospection
import Mathlib.FieldTheory.Finite.Basic

namespace Paper7.NativeAKS
open Polynomial

def residueSet (r n p:ℕ):Finset ℕ:=
  ((Finset.range (r-1)).product (Finset.range (r-1))).image (fun ij=>n^ij.1*p^ij.2%r)

theorem residueSet_range (r n p:ℕ) (prime:r.Prime):
    ∀u∈residueSet r n p,u<r:=by
  intro u hu
  obtain ⟨ij,_,rfl⟩:=Finset.mem_image.mp hu
  exact Nat.mod_lt _ prime.pos

theorem residueSet_card (r n p:ℕ) (prime:r.Prime):(residueSet r n p).card≤r:=by
  have sub:residueSet r n p⊆Finset.range r:=fun _ h=>Finset.mem_range.mpr (residueSet_range r n p prime _ h)
  simpa only [Finset.card_range] using Finset.card_le_card sub

theorem residue_represented (r n p:ℕ) (prime:r.Prime) (rn:¬r∣n) (rp:¬r∣p) (i j:ℕ):
    n^i*p^j%r∈residueSet r n p:=by
  letI:Fact r.Prime:=⟨prime⟩
  have nn:(n:ZMod r)≠0:=fun h=>rn ((ZMod.natCast_eq_zero_iff n r).mp h)
  have pn:(p:ZMod r)≠0:=fun h=>rp ((ZMod.natCast_eq_zero_iff p r).mp h)
  have period:0<r-1:=by have:=prime.two_le;omega
  have nexp:=eval_power_mod (ZMod.pow_card_sub_one_eq_one nn) i
  have pexp:=eval_power_mod (ZMod.pow_card_sub_one_eq_one pn) j
  apply Finset.mem_image.mpr
  refine ⟨(i%(r-1),j%(r-1)),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ period),Finset.mem_range.mpr (Nat.mod_lt _ period)⟩,?_⟩
  apply (ZMod.natCast_eq_natCast_iff' _ _ r).mp
  push_cast
  rw [←nexp,←pexp]

theorem separated_powers (r n K i j:ℕ) (prime:r.Prime) (large:1<n) (rn:¬r∣n)
    (avoid:∀a,0<a→a≤K→¬r∣n^a-1) (order:i<j) (limit:j≤K):n^i%r≠n^j%r:=by
  letI:Fact r.Prime:=⟨prime⟩
  have nn:(n:ZMod r)≠0:=fun h=>rn ((ZMod.natCast_eq_zero_iff n r).mp h)
  intro eq_
  have cast:(n:ZMod r)^i=(n:ZMod r)^j:=by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff' (n^i) (n^j) r).mpr eq_
  have power:(n:ZMod r)^(j-i)=1:=by
    have exp:j=i+(j-i):=by omega
    rw [exp,pow_add] at cast
    exact (mul_left_cancel₀ (pow_ne_zero i nn) (by simpa only [mul_one] using cast.symm))
  have one:1≤n^(j-i):=Nat.one_le_pow _ _ (by omega)
  have zero:((n^(j-i)-1:ℕ):ZMod r)=0:=by
    rw [Nat.cast_sub one,Nat.cast_pow,Nat.cast_one,power,sub_self]
  exact avoid (j-i) (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp zero)

theorem residueSet_large (r n p K:ℕ) (prime:r.Prime) (large:1<n) (rn:¬r∣n) (rp:¬r∣p)
    (avoid:∀a,0<a→a≤K→¬r∣n^a-1):K<(residueSet r n p).card:=by
  have maps:∀i∈Finset.range (K+1),n^i%r∈residueSet r n p:=by
    intro i _
    simpa only [pow_zero,mul_one] using residue_represented r n p prime rn rp i 0
  have inject:Set.InjOn (fun i=>n^i%r) (Finset.range (K+1):Set ℕ):=by
    intro i hi j hj eq_
    have ib:=Finset.mem_range.mp hi
    have jb:=Finset.mem_range.mp hj
    rcases lt_trichotomy i j with order|same|order
    · exact False.elim (separated_powers r n K i j prime large rn avoid order (by omega) eq_)
    · exact same
    · exact False.elim (separated_powers r n K j i prime large rn avoid order (by omega) eq_.symm)
  have cardinal:=Finset.card_le_card_of_injOn (f:=fun i=>n^i%r) maps inject
  rw [Finset.card_range] at cardinal
  omega

variable {F:Type*} [CommRing F]
theorem residue_witnesses {r n p:ℕ} {f:F[X]} (hn:Introspective r n f) (hp:Introspective r p f):
    ∀u∈residueSet r n p,∃m,m%r=u ∧ Introspective r m f:=by
  intro u hu
  obtain ⟨ij,_,rfl⟩:=Finset.mem_image.mp hu
  exact ⟨n^ij.1*p^ij.2,rfl,introspective_mul_index (introspective_pow_index hn _) (introspective_pow_index hp _)⟩

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.residueSet_large
#print axioms Paper7.NativeAKS.residue_witnesses
