import Paper7.NativeRationalPrimeStar
import Mathlib.Data.Nat.Size

namespace Paper7.NativeRationalPrimeStar
open scoped BigOperators

theorem inclusive_primes (d:ℕ) (large:2≤d):
    NormalBarrier.Isolation.primes (2^d)=primesBelow d:=by
  ext p
  simp only [NormalBarrier.Isolation.primes,primesBelow,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨bound,prime⟩
    have ne:p≠2^d:=fun eq_=>Nat.Prime.not_prime_pow large (eq_ ▸ prime)
    exact ⟨by omega,prime⟩
  · rintro ⟨bound,prime⟩
    exact ⟨by omega,prime⟩

theorem central_bound (d:ℕ) (large:2≤d):
    Nat.centralBinom (2^(d-1))≤(∏p∈primesBelow d,p)^d:=by
  let n:=2^(d-1)
  have top:2*n=2^d:=by
    dsimp only [n]
    rw [Nat.mul_comm,←pow_succ,Nat.sub_add_cancel (by omega:1≤d)]
  have exponents (p:ℕ) (prime:p.Prime):(Nat.centralBinom n).factorization p≤d:=by
    have bound:=Nat.pow_factorization_choose_le (p:=p) (k:=n) (n:=2*n) (Nat.mul_pos (by decide) (by exact Nat.two_pow_pos _))
    change p^(Nat.centralBinom n).factorization p≤2*n at bound
    rw [top] at bound
    have h:2^(Nat.centralBinom n).factorization p≤2^d:=
      (Nat.pow_le_pow_left prime.two_le _).trans bound
    exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp h
  rw [←inclusive_primes d large,←Nat.prod_pow_factorization_centralBinom,←Finset.prod_pow]
  unfold NormalBarrier.Isolation.primes
  rw [←top,Finset.prod_filter]
  apply Finset.prod_le_prod'
  intro p _
  split_ifs with prime
  · exact Nat.pow_le_pow_right prime.pos (exponents p prime)
  · simp only [Nat.factorization_eq_zero_of_non_prime _ prime,pow_zero,le_refl]

theorem denominator_bits (d:ℕ) (large:3≤d):
    2^(d-1)<d*(reciprocalSum (primesBelow d)).den.size:=by
  let n:=2^(d-1)
  let D:=∏p∈primesBelow d,p
  have nlarge:4≤n:=by
    have h:=Nat.pow_le_pow_right (n:=2) (by decide:0<2) (show 2≤d-1 by omega)
    exact h
  have cb:Nat.centralBinom n≤D^d:=central_bound d (by omega)
  have top:D^d≤2^(D.size*d):=by
    have h:=Nat.pow_le_pow_left (Nat.lt_size_self D).le d
    simpa only [←pow_mul] using h
  have contradiction:4^n<2^n*2^(D.size*d):=
    (Nat.four_pow_lt_mul_centralBinom n nlarge).trans_le
      (Nat.mul_le_mul (Nat.lt_two_pow_self).le (cb.trans top))
  have base:4^n=2^(2*n):=by rw [pow_mul];rfl
  rw [base,←pow_add] at contradiction
  have exponent:2*n<n+D.size*d:=(Nat.pow_lt_pow_iff_right (by decide:1<2)).mp contradiction
  rw [denominator (primesBelow d) (fun p hp=>(Finset.mem_filter.mp hp).2)]
  change n<d*D.size
  nlinarith

theorem actual_star_bits (d:ℕ) (large:3≤d):
    2^(d-1)<d*(∑σ:Fin d→Bool,∏i:Fin (d+1),weight i σ).den.size:=by
  rw [star_contraction]
  exact denominator_bits d large

end Paper7.NativeRationalPrimeStar
#print axioms Paper7.NativeRationalPrimeStar.actual_star_bits
