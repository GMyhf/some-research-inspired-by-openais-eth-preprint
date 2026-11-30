import Paper7.WilliamsIKWProtocolInterface
import Mathlib.Data.Nat.Choose.Factorization

/-! A polynomial interval suffices for the generator. A central binomial
coefficient at k² has a prime factor at least k whenever k ≥ 16. -/
namespace Paper7.WilliamsIKW.Moduli
open Finset
open scoped BigOperators
theorem central_lower (n:ℕ):2^n≤n.centralBinom:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    have step:=Nat.succ_mul_centralBinom_succ n
    apply Nat.le_of_mul_le_mul_left (c:=n+1) _ (Nat.succ_pos n)
    rw [step,pow_succ]
    nlinarith only [Nat.mul_le_mul_left (2*(n+1)) ih,Nat.zero_le (n*n.centralBinom)]
theorem quadratic_gap (x:ℕ) (h:16≤x):2*x^2<2^x:=by
  induction x,h using Nat.le_induction with
  | base=>decide
  | succ x hx ih=>
    have room:0≤(x-1)*(x-2):=Nat.zero_le _
    have h1:x-1+1=x:=by omega
    have h2:x-2+2=x:=by omega
    have product: (x-1)*(x-2)+3*x=x^2+2:=by
      calc _=((x-1)+1)*((x-2)+2)+2:=by nlinarith [h1,h2]
           _=_:=by rw [h1,h2];ring
    rw [pow_succ 2 x];nlinarith only [ih,room,product,hx]
theorem prime_between (n:ℕ):∃q:ℕ,q.Prime ∧ n<q ∧ q≤2*(n+16)^2:=by
  classical
  let k:=n+16;let s:=k^2
  have kpos:0<k:=by dsimp [k];omega
  have spos:0<s:=pow_pos kpos _
  by_contra! none_
  let term:=fun p:ℕ=>p^s.centralBinom.factorization p
  have inside:Finset.range k⊆Finset.range (2*s+1):=by
    apply Finset.range_mono;dsimp only [s];nlinarith [Nat.mul_self_le_mul_self (show 1≤k from kpos)]
  have shift:(Finset.range k).prod term=s.centralBinom:=by
    rw [←Nat.prod_pow_factorization_centralBinom s]
    apply Finset.prod_subset inside;intro p up out
    have low:k≤p:=by simpa using out
    have high:p≤2*s:=by exact Nat.le_of_lt_succ (Finset.mem_range.mp up)
    have np:¬p.Prime:=fun prime=>Nat.not_lt_of_ge high (none_ p prime (by dsimp only [k] at low;omega))
    simp [Nat.factorization_eq_zero_of_non_prime _ np]
  have small:s.centralBinom≤(2*s)^k:=calc
    _=Finset.prod (Finset.range k) term:=shift.symm
    _≤(Finset.range k).prod (fun _=>2*s):=by
      apply Finset.prod_le_prod';intro p _
      simpa only [term,Nat.centralBinom_eq_two_mul_choose] using
        (Nat.pow_factorization_choose_le (p:=p) (k:=s) (n:=2*s) (by omega))
    _=_:=by simp
  have gap:=quadratic_gap k (by dsimp only [k];omega)
  have strict:(2*s)^k<(2^k)^k:=Nat.pow_lt_pow_left gap (Nat.ne_of_gt kpos)
  rw [←pow_mul,←pow_two] at strict
  exact (not_lt_of_ge (central_lower s)) (small.trans_lt strict)
end Paper7.WilliamsIKW.Moduli
#print axioms Paper7.WilliamsIKW.Moduli.prime_between
