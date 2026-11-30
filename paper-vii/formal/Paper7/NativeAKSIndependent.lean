import Paper7.NativeAKSResidues
import Mathlib.Data.Nat.Factorization.PrimePow

namespace Paper7.NativeAKS

theorem other_prime (n p:ℕ) (prime:p.Prime) (divides:p∣n) (notpower:¬IsPrimePow n):
    ∃q,q.Prime ∧ q∣n ∧ q≠p:=by
  by_contra! none
  apply notpower
  apply isPrimePow_iff_unique_prime_dvd.mpr
  exact ⟨p,⟨prime,divides⟩,fun q h=>none q h.1 h.2⟩

theorem independent_indices (n p q:ℕ) (positive:0<n) (pp:p.Prime) (qp:q.Prime)
    (qd:q∣n) (different:q≠p) (i j i' j':ℕ)
    (same:n^i*p^j=n^i'*p^j'):i=i' ∧ j=j':=by
  have nz:n≠0:=Nat.ne_of_gt positive
  have qpos:0<n.factorization q:=qp.factorization_pos_of_dvd nz qd
  have pq:p.factorization q=0:=by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dvd
    exact different ((Nat.prime_dvd_prime_iff_eq qp pp).mp dvd)
  have factors:=congrArg (fun a:ℕ=>a.factorization q) same
  simp only [Nat.factorization_mul (pow_ne_zero _ nz) (pow_ne_zero _ pp.ne_zero),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,pq,mul_zero,add_zero] at factors
  have isame:i=i':=Nat.eq_of_mul_eq_mul_right qpos factors
  have poweq:p^j=p^j':=Nat.eq_of_mul_eq_mul_left (Nat.pow_pos positive) (by simpa only [isame] using same)
  have jsame:j=j':=Nat.pow_right_injective pp.two_le poweq
  exact ⟨isame,jsame⟩

theorem nonpower_independent (n p:ℕ) (positive:0<n) (pp:p.Prime) (pd:p∣n)
    (notpower:¬IsPrimePow n):Function.Injective (fun ij:ℕ×ℕ=>n^ij.1*p^ij.2):=by
  obtain ⟨q,qp,qd,different⟩:=other_prime n p pp pd notpower
  intro ij kl same
  obtain ⟨first,second⟩:=independent_indices n p q positive pp qp qd different ij.1 ij.2 kl.1 kl.2 same
  exact Prod.ext first second

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.nonpower_independent
