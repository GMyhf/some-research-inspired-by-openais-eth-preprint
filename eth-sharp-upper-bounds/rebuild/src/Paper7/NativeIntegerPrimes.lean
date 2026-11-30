import Paper7.NormalBarrierPrimes

/-! The exact cutoff in D2 supplies enough odd primes for signed
reconstruction. The original cutoff 16(B+2)^2 is preserved. -/
namespace Paper7.NativeIntegerPrimes
open scoped BigOperators
open NormalBarrier.Isolation

theorem primorial_strong (J:ℕ) : 2^(J+2)<∏p∈primes (cap J),p := by
  let j := J+2
  let n := 8*j^2
  let L := 4+2*j
  have capEq : cap J=2*n := by dsimp [cap,n,j]; ring
  have nbig : 4≤n := by dsimp [n,j]; nlinarith [Nat.one_le_pow 2 (J+2) (by omega)]
  have jpow : j≤2^j := (Nat.lt_two_pow_self).le
  have cost : 2*n≤2^L := by
    have sq := Nat.mul_le_mul jpow jpow
    change 2*(8*j^2)≤2^(4+2*j)
    rw [pow_add, two_mul j, pow_add]
    norm_num
    nlinarith
  have exponents (p:ℕ) (hp:p.Prime) : (Nat.centralBinom n).factorization p≤L := by
    have bound := Nat.pow_factorization_choose_le (p := p) (k := n) (n := 2*n) (by omega)
    change p^(Nat.centralBinom n).factorization p≤2*n at bound
    have pow_le := (Nat.pow_le_pow_left hp.two_le ((Nat.centralBinom n).factorization p)).trans (bound.trans cost)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pow_le
  have cb : Nat.centralBinom n≤(∏p∈primes (cap J),p)^L := by
    rw [←Nat.prod_pow_factorization_centralBinom,←Finset.prod_pow]
    unfold primes
    rw [capEq,Finset.prod_filter]
    apply Finset.prod_le_prod'
    intro p _
    split_ifs with hp
    · exact Nat.pow_le_pow_right hp.pos (exponents p hp)
    · simp [Nat.factorization_eq_zero_of_non_prime _ hp]
  by_contra! small
  have cb' := cb.trans (Nat.pow_le_pow_left small L)
  have ex : (J+2)*L≤n := by dsimp [n,j,L]; nlinarith
  have nle : n≤2^n := (Nat.lt_two_pow_self).le
  have absurd := (Nat.four_pow_lt_mul_centralBinom n nbig).trans_le (Nat.mul_le_mul nle cb')
  rw [←pow_mul,←pow_add] at absurd
  have left : 4^n=2^(n+n) := by rw [pow_add,←mul_pow]; rfl
  rw [left] at absurd
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left ex n))) absurd


def oddPrimes (B:ℕ):Finset ℕ:=(primes (cap B)).erase 2

theorem two_present (B:ℕ):2∈primes (cap B):=by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_,by decide⟩
  dsimp [cap];nlinarith [Nat.one_le_pow 2 (B+2) (by omega)]

theorem odd_product (B:ℕ):2^(B+1)<∏p∈oddPrimes B,p:=by
  have all_:=primorial_strong B
  have split:=Finset.mul_prod_erase (primes (cap B)) (fun p:ℕ=>p) (two_present B)
  rw [←split] at all_
  rw [show B+2=(B+1)+1 by omega,pow_succ] at all_
  change 2^(B+1)<∏p∈(primes (cap B)).erase 2,p
  nlinarith

theorem members (B p:ℕ) (h:p∈oddPrimes B):p.Prime ∧ 2<p ∧ p≤16*(B+2)^2:=by
  obtain ⟨ne,mem⟩:=Finset.mem_erase.mp h
  obtain ⟨bound,prime⟩:=Finset.mem_filter.mp mem
  have p2:=prime.two_le
  exact ⟨prime,by omega,by have:=Finset.mem_range.mp bound;exact Nat.le_of_lt_succ this⟩

end Paper7.NativeIntegerPrimes
#print axioms Paper7.NativeIntegerPrimes.odd_product
