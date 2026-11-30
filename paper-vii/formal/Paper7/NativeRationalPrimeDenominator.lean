import Paper7.NativeRationalCommonDenominator
import Paper7.NativeIntegerPrimes
import Mathlib.Data.Nat.GCD.BigOperators

namespace Paper7.NativeRationalPrimeStar
open scoped BigOperators

def reciprocalSum (s:Finset ℕ):ℚ:=∑p∈s,(1:ℚ)/(p:ℚ)

theorem coprime_representation (s:Finset ℕ) (primes:∀p∈s,p.Prime):
    ∃a:ℕ,Nat.Coprime a (∏p∈s,p) ∧ reciprocalSum s=(a:ℚ)/((∏p∈s,p:ℕ):ℚ):=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact ⟨0,by simp,by simp [reciprocalSum]⟩
  | @insert p s fresh ih=>
    have prime:=primes p (Finset.mem_insert_self ..)
    have tail:∀q∈s,q.Prime:=fun q hq=>primes q (Finset.mem_insert_of_mem hq)
    obtain ⟨a,co,value⟩:=ih tail
    let D:=∏q∈s,q
    have dp:0<D:=Finset.prod_pos (fun q hq=>(tail q hq).pos)
    have pd:Nat.Coprime p D:=Nat.coprime_prod_right_iff.mpr (fun q hq=>
      (Nat.coprime_primes prime (tail q hq)).mpr (fun eq_=>fresh (eq_ ▸ hq)))
    have first:Nat.Coprime (p*a+D) p:=by
      rw [Nat.coprime_mul_left_add_left]
      exact pd.symm
    have second:Nat.Coprime (p*a+D) D:=by
      rw [Nat.coprime_add_self_left]
      exact pd.mul_left co
    refine ⟨p*a+D,?_,?_⟩
    · rw [Finset.prod_insert fresh]
      exact first.mul_right second
    · rw [reciprocalSum,Finset.sum_insert fresh]
      change (1:ℚ)/(p:ℚ)+reciprocalSum s=_
      rw [value,Finset.prod_insert fresh]
      change (1:ℚ)/(p:ℚ)+(a:ℚ)/(D:ℚ)=((p*a+D:ℕ):ℚ)/((p*D:ℕ):ℚ)
      have pn:(p:ℚ)≠0:=by exact_mod_cast prime.ne_zero
      have dn:(D:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt dp)
      push_cast
      field_simp
      ring

theorem denominator (s:Finset ℕ) (primes:∀p∈s,p.Prime):
    (reciprocalSum s).den=∏p∈s,p:=by
  obtain ⟨a,co,value⟩:=coprime_representation s primes
  have positive:0<∏p∈s,p:=Finset.prod_pos (fun p hp=>(primes p hp).pos)
  rw [value]
  have h:=Rat.den_div_eq_of_coprime (a:=(a:ℤ)) (b:=((∏p∈s,p:ℕ):ℤ))
    (by exact_mod_cast positive) (by simpa only [Int.natAbs_natCast] using co)
  simpa only [Int.cast_natCast,Int.natCast_inj] using h

end Paper7.NativeRationalPrimeStar
#print axioms Paper7.NativeRationalPrimeStar.denominator
