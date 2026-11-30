import Paper7.NativeAKSCyclic
import Paper7.NativeAKSCorrectness

namespace Paper7.NativeAKS

theorem cyclic_accepted_prime (n r:ℕ) (large:1<n) (prime:r.Prime)
    (rn:¬r∣n) (avoid:∀a,0<a→a≤orderBudget n.size→¬r∣n^a-1)
    (free:PowerFree n) (divisors:SmallDivisors n r) (tested:CyclicTested n r):n.Prime:=by
  by_cases small:n≤r
  · exact small_branch n r large small divisors
  · let p:=n.minFac
    have pp:p.Prime:=Nat.minFac_prime (by omega:n≠1)
    have pd:p∣n:=Nat.minFac_dvd n
    have pbig:r<p:=by
      by_contra fail
      have eq_:=divisors p pp.two_le (by omega) pd
      omega
    have power:=cyclic_primePower r n p prime pp large pd rn pbig avoid tested
    obtain ⟨q,k,qp,kpos,value⟩:=(isPrimePow_nat_iff n).mp power
    by_cases one:k=1
    · rw [one,pow_one] at value
      exact value ▸ qp
    · exact False.elim (free q k qp.one_lt (by omega) value.symm)

theorem prime_iff_cyclic_certificate (n:ℕ):n.Prime ↔ 1<n ∧
    ∃r,r.Prime ∧ r≤primeLimit n.size ∧ ¬r∣n ∧
      (∀a,0<a→a≤orderBudget n.size→¬r∣n^a-1) ∧ PowerFree n ∧ SmallDivisors n r ∧ CyclicTested n r:=by
  constructor
  · intro prime
    obtain ⟨r,rp,bound,rn,avoid⟩:=original_prime n prime.one_lt
    exact ⟨prime.one_lt,r,rp,bound,rn,avoid,prime_powerFree n prime,
      prime_smallDivisors n r prime,prime_cyclicTested n r prime⟩
  · rintro ⟨large,r,prime,_,rn,avoid,free,small,tested⟩
    exact cyclic_accepted_prime n r large prime rn avoid free small tested

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.prime_iff_cyclic_certificate
