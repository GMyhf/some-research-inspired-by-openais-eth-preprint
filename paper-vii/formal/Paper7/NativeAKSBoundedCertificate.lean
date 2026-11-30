import Paper7.NativeAKSCyclicCorrectness
import Paper7.NativeOrderLoop

namespace Paper7.NativeAKS

def BoundedCertificate (N L r:ℕ):Prop:=r.Prime ∧ ¬r∣N ∧
  (∀i,0 < i→i≤orderBudget L→¬r∣N^i-1) ∧ SmallDivisors N r ∧ (N≤r ∨ CyclicTested N r)

theorem bounded_accepted_prime (N L r:ℕ) (large:1<N) (size:N<2^L) (free:PowerFree N)
    (accepted:BoundedCertificate N L r):N.Prime:=by
  obtain ⟨prime,rn,avoid,small,branch⟩:=accepted
  rcases branch with little|tested
  · exact small_branch N r large little small
  · have limit:orderBudget N.size≤orderBudget L:=by
      unfold orderBudget
      exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.size_le.mpr size) 2)
    exact cyclic_accepted_prime N r large prime rn (fun i lo hi=>avoid i lo (hi.trans limit)) free small tested

theorem separating_odd_prime (N L:ℕ) (large:1<N) (size:N<2^L):
    ∃r,3≤r ∧ r≤primeLimit L ∧ r.Prime ∧ ¬r∣N ∧
      ∀i,0 < i→i≤orderBudget L→¬r∣N^i-1:=by
  obtain ⟨r,prime,bound,rn,avoid⟩:=separating_prime N L large size.le
  have lp:0<L:=by
    by_contra fail
    have z:L=0:=by omega
    rw [z,pow_zero] at size
    omega
  have notTwo:r≠2:=by
    intro eq_
    subst r
    have positive:0<orderBudget L:=by unfold orderBudget;positivity
    have tests:=(NativeOrderMachine.avoids_iff N (orderBudget L) 2 (by omega) (by decide)).mpr avoid
    have no:=tests 0 positive
    simp only [Nat.zero_add,pow_one] at no
    have nonzero:N%2≠0:=by intro z;exact rn (Nat.dvd_of_mod_eq_zero z)
    have lt:=Nat.mod_lt N (by decide:0<2)
    exact no (by omega)
  exact ⟨r,by have:=prime.two_le;omega,bound,prime,rn,avoid⟩

theorem prime_bounded_certificate (N L:ℕ) (prime:N.Prime) (size:N<2^L):
    ∃r,3≤r ∧ r≤primeLimit L ∧ BoundedCertificate N L r:=by
  obtain ⟨r,lower,upper,rp,rn,avoid⟩:=separating_odd_prime N L prime.one_lt size
  exact ⟨r,lower,upper,rp,rn,avoid,prime_smallDivisors N r prime,Or.inr (prime_cyclicTested N r prime)⟩

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.bounded_accepted_prime
#print axioms Paper7.NativeAKS.prime_bounded_certificate
