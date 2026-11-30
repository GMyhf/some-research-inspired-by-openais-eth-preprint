import Paper7.NativeCRTIteration

namespace Paper7.NativeCRTIteration
open NativeIntegerCRT

theorem exact_integer (B:ℕ) (z:ℤ) (r:ℕ→ℕ) (bound:z.natAbs≤2^B)
    (answers:∀q<NormalBarrier.Isolation.cap B+1,q.Prime→ q≠2→ r q=(z:ZMod q).val):
    centered (state r (NormalBarrier.Isolation.cap B+1)).1
      (state r (NormalBarrier.Isolation.cap B+1)).2=z:=by
  let N:=NormalBarrier.Isolation.cap B+1
  let P:=(state r N).1
  let X:=(state r N).2
  have product_:P=(primeList B).prod:=product r N
  have small:∀q<N,q.Prime→ q≠2→ r q<q:=by
    intro q hq qp qtwo
    letI:Fact q.Prime:=⟨qp⟩
    rw [answers q hq qp qtwo]
    exact ZMod.val_lt _
  have full:=complete r N small
  have primes:∀q∈primeList B,q.Prime:=by
    intro q hq
    exact (NativeIntegerPrimes.members B q ((NativeIntegerCRT.members B q).mp hq)).1
  have pairwise_:=prime_pairwise _ (primeList_nodup B) primes
  have congruence:(P:ℤ)∣z-(X:ℤ):=by
    rw [product_]
    apply Int.natCast_dvd.mpr
    apply product_divides _ pairwise_
    intro q hq
    have h:(q<N ∧ q.Prime ∧ q≠2):=(member q N).mp hq
    letI:Fact q.Prime:=⟨h.2.1⟩
    have value:((X:ℕ):ZMod q)=(z:ZMod q):=by
      apply ZMod.val_injective
      rw [ZMod.val_natCast,full.2 q h.1 h.2.1 h.2.2,answers q h.1 h.2.1 h.2.2]
    have zero:((z-(X:ℤ):ℤ):ZMod q)=0:=by
      rw [Int.cast_sub,Int.cast_natCast,value,sub_self]
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp zero)
  have large:2^(B+1)<P:=by
    rw [product_,primeList_product]
    exact NativeIntegerPrimes.odd_product B
  have enough:2*z.natAbs<P:=by rw [pow_succ] at large;omega
  exact centered_unique P X z full.1 enough congruence

end Paper7.NativeCRTIteration
#print axioms Paper7.NativeCRTIteration.exact_integer
