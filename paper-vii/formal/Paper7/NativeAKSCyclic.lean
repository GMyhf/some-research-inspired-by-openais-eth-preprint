import Paper7.NativeAKSCorrectness
import Mathlib.Algebra.MonoidAlgebra.Lift

namespace Paper7.NativeAKS
open Polynomial
open scoped BigOperators

abbrev Cyclic (n r:ℕ):=AddMonoidAlgebra (ZMod n) (ZMod r)
instance cyclicChar (n r:ℕ):CharP (Cyclic n r) n where
  cast_eq_zero_iff a:=by
    rw [AddMonoidAlgebra.natCast_def,Finsupp.single_eq_zero]
    exact CharP.cast_eq_zero_iff (ZMod n) n a

noncomputable def generator (n r:ℕ):Cyclic n r:=Finsupp.single 1 1
noncomputable def cyclicLinear (n r a:ℕ):Cyclic n r:=generator n r+(a:Cyclic n r)
def CyclicTested (n r:ℕ):Prop:=∀a<r,(cyclicLinear n r a)^n=(generator n r)^n+(a:Cyclic n r)

theorem prime_cyclicTested (n r:ℕ) (prime:n.Prime):CyclicTested n r:=by
  letI:Fact n.Prime:=⟨prime⟩
  intro a _
  change ((generator n r)+(a:Cyclic n r))^n=_
  rw [add_pow_char]
  have fixed:(a:Cyclic n r)^n=(a:Cyclic n r):=frobenius_natCast (Cyclic n r) n a
  rw [fixed]

variable {F:Type*} [Field F]
noncomputable def rootPowers (r:ℕ) [NeZero r] (x:F) (hx:x^r=1):Multiplicative (ZMod r)→*F where
  toFun a:=x^(Multiplicative.toAdd a).val
  map_one':=by
    change x^(0:ZMod r).val=1
    rw [ZMod.val_zero,pow_zero]
  map_mul' a b:=by
    change x^((Multiplicative.toAdd a)+(Multiplicative.toAdd b)).val=
      x^(Multiplicative.toAdd a).val*x^(Multiplicative.toAdd b).val
    rw [ZMod.val_add,←eval_power_mod hx,pow_add]

noncomputable def cyclicEval (n r p:ℕ) [NeZero r] [CharP F p] (pd:p∣n) (x:F) (hx:x^r=1):Cyclic n r→+*F:=
  AddMonoidAlgebra.liftNCRingHom (ZMod.castHom pd F) (rootPowers r x hx) (fun _ _=>Commute.all ..)

theorem cyclicEval_generator (n r p:ℕ) [NeZero r] [CharP F p] (pd:p∣n)
    (large:1<r) (x:F) (hx:x^r=1):cyclicEval n r p pd x hx (generator n r)=x:=by
  rw [cyclicEval,generator,AddMonoidAlgebra.liftNCRingHom_single,map_one,one_mul]
  change x^(1:ZMod r).val=x
  rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt large,pow_one]

theorem cyclic_introspective (n r p:ℕ) [CharP F p] (pd:p∣n) (large:1<r) (tested:CyclicTested n r):
    ∀a<r,Introspective r n (linear a:F[X]):=by
  letI:NeZero r:=⟨by omega⟩
  intro a ha x hx
  have h:=congrArg (cyclicEval n r p pd x hx) (tested a ha)
  simp only [map_pow,cyclicLinear,map_add,map_natCast,cyclicEval_generator n r p pd large x hx] at h
  simpa only [linear,eval_add,eval_X,eval_C] using h

theorem cyclic_primePower (r n p:ℕ) (prime:r.Prime) (pp:p.Prime)
    (large:1<n) (pd:p∣n) (rn:¬r∣n) (pbig:r<p)
    (avoid:∀a,0<a→a≤orderBudget n.size→¬r∣n^a-1)
    (tested:CyclicTested n r):IsPrimePow n:=by
  letI:Fact p.Prime:=⟨pp⟩
  have rp:¬r∣p:=fun h=>((Nat.prime_dvd_prime_iff_eq prime pp).mp h).not_lt pbig
  letI:NeZero r:=⟨prime.ne_zero⟩
  letI:NeZero (r:ZMod p):=⟨fun h=>
    (Nat.not_dvd_of_pos_of_lt prime.pos pbig) ((ZMod.natCast_eq_zero_iff r p).mp h)⟩
  let F:=AlgebraicClosure (ZMod p)
  obtain ⟨ζ,primitive⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot F r
  have Lpos:0<n.size:=by
    have h:=Nat.lt_size_self n
    by_contra zero
    have z:n.size=0:=by omega
    rw [z,pow_zero] at h
    omega
  exact introspective_primePower r n p n.size prime large pd rn rp pbig Lpos
    (Nat.lt_size_self n).le avoid ζ primitive (cyclic_introspective (F:=F) n r p pd prime.one_lt tested)

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.prime_cyclicTested
#print axioms Paper7.NativeAKS.cyclic_primePower
