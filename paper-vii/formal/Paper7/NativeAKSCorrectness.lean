import Paper7.NativeAKSTests

namespace Paper7.NativeAKS

def PowerFree (n:ℕ):Prop:=∀a k:ℕ,1<a→1<k→n≠a^k
def SmallDivisors (n r:ℕ):Prop:=∀d:ℕ,2≤d→d≤r→d∣n→n=d

theorem prime_powerFree (n:ℕ) (prime:n.Prime):PowerFree n:=by
  intro a k _ large eq_
  exact Nat.Prime.not_prime_pow (by omega) (eq_ ▸ prime)

theorem prime_smallDivisors (n r:ℕ) (prime:n.Prime):SmallDivisors n r:=by
  intro d large _ dvd
  rcases (Nat.dvd_prime prime).mp dvd with one|eq_
  · omega
  · exact eq_.symm

theorem small_branch (n r:ℕ) (large:1<n) (small:n≤r) (divisors:SmallDivisors n r):n.Prime:=by
  have pp:=Nat.minFac_prime (by omega:n≠1)
  have pd:=Nat.minFac_dvd n
  have pn:n.minFac≤n:=Nat.le_of_dvd (by omega) pd
  have eq_:=divisors n.minFac pp.two_le (pn.trans small) pd
  exact eq_.symm ▸ pp

theorem accepted_prime (n r:ℕ) (large:1<n) (prime:r.Prime)
    (rn:¬r∣n) (avoid:∀a,0<a→a≤orderBudget n.size→¬r∣n^a-1)
    (free:PowerFree n) (divisors:SmallDivisors n r) (tested:Tested n r):n.Prime:=by
  by_cases small:n≤r
  · exact small_branch n r large small divisors
  · let p:=n.minFac
    have pp:p.Prime:=Nat.minFac_prime (by omega:n≠1)
    have pd:p∣n:=Nat.minFac_dvd n
    have pbig:r<p:=by
      by_contra fail
      have eq_:=divisors p pp.two_le (by omega) pd
      omega
    have power:=tested_primePower r n p prime pp large pd rn pbig avoid tested
    obtain ⟨q,k,qp,kpos,value⟩:=(isPrimePow_nat_iff n).mp power
    by_cases one:k=1
    · rw [one,pow_one] at value
      exact value ▸ qp
    · exact False.elim (free q k qp.one_lt (by omega) value.symm)

theorem prime_certificate (n:ℕ) (prime:n.Prime):
    ∃r,r.Prime ∧ r≤primeLimit n.size ∧ ¬r∣n ∧
      (∀a,0<a→a≤orderBudget n.size→¬r∣n^a-1) ∧ PowerFree n ∧ SmallDivisors n r ∧ Tested n r:=by
  obtain ⟨r,rp,bound,rn,avoid⟩:=original_prime n prime.one_lt
  exact ⟨r,rp,bound,rn,avoid,prime_powerFree n prime,prime_smallDivisors n r prime,prime_tested n r prime⟩

theorem prime_iff_certificate (n:ℕ):n.Prime ↔ 1<n ∧
    ∃r,r.Prime ∧ r≤primeLimit n.size ∧ ¬r∣n ∧
      (∀a,0<a→a≤orderBudget n.size→¬r∣n^a-1) ∧ PowerFree n ∧ SmallDivisors n r ∧ Tested n r:=by
  constructor
  · intro prime
    exact ⟨prime.one_lt,prime_certificate n prime⟩
  · rintro ⟨large,r,prime,_,rn,avoid,free,small,tested⟩
    exact accepted_prime n r large prime rn avoid free small tested

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.accepted_prime
#print axioms Paper7.NativeAKS.prime_iff_certificate
