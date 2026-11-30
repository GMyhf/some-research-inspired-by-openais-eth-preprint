import Paper7.NativeAKSGap
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace Paper7.NativeAKS
open Polynomial

def Tested (n r:ℕ):Prop:=∀a<r,
  (X^r-1:(ZMod n)[X])∣(X+C (a:ZMod n))^n-(X^n+C (a:ZMod n))

theorem prime_tested (n r:ℕ) (prime:n.Prime):Tested n r:=by
  letI:Fact n.Prime:=⟨prime⟩
  intro a _
  have fixed:(a:ZMod n)^n=(a:ZMod n):=frobenius_natCast (ZMod n) n a
  rw [add_pow_char,←map_pow,fixed,sub_self]
  exact dvd_zero _

variable {F:Type*} [Field F]
theorem tested_introspective (n r p:ℕ) [CharP F p] (pd:p∣n) (tested:Tested n r):
    ∀a<r,Introspective r n (linear a:F[X]):=by
  intro a ha x hx
  let φ:ZMod n→+*F:=ZMod.castHom pd F
  have root:Polynomial.eval₂ φ x (X^r-1:(ZMod n)[X])=0:=by
    simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_one,hx,sub_self]
  have zero:=Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ x (tested a ha) root
  simp only [eval₂_sub,eval₂_pow,eval₂_add,eval₂_X,map_natCast,eval₂_natCast] at zero
  simpa only [linear,eval_add,eval_X,eval_C] using sub_eq_zero.mp zero

theorem tested_primePower (r n p:ℕ) (prime:r.Prime) (pp:p.Prime)
    (large:1<n) (pd:p∣n) (rn:¬r∣n) (pbig:r<p)
    (avoid:∀a,0<a→a≤orderBudget n.size→¬r∣n^a-1)
    (tested:Tested n r):IsPrimePow n:=by
  letI:Fact p.Prime:=⟨pp⟩
  have rp:¬r∣p:=fun h=>((Nat.prime_dvd_prime_iff_eq prime pp).mp h).not_lt pbig
  letI:NeZero r:=⟨prime.ne_zero⟩
  have rcast:(r:ZMod p)≠0:=fun h=>
    (Nat.not_dvd_of_pos_of_lt prime.pos pbig) ((ZMod.natCast_eq_zero_iff r p).mp h)
  letI:NeZero (r:ZMod p):=⟨rcast⟩
  let F:=AlgebraicClosure (ZMod p)
  obtain ⟨ζ,primitive⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot F r
  have Lpos:0<n.size:=by
    have h:=Nat.lt_size_self n
    by_contra zero
    have z:n.size=0:=by omega
    rw [z,pow_zero] at h
    omega
  exact introspective_primePower r n p n.size prime large pd rn rp pbig Lpos
    (Nat.lt_size_self n).le avoid ζ primitive (tested_introspective (F:=F) n r p pd tested)

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.prime_tested
#print axioms Paper7.NativeAKS.tested_primePower
