import Paper7.CircuitBlocksIntegerWeights
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Lemmas

/-! The finite-field candidate is fast on one pair. Its expanded
bivariate form nevertheless has every complementary exponent pair. -/

namespace Paper7.CircuitBlocks.Channels
open Polynomial
open scoped BigOperators

def powers [Monoid F] (a : F) : ℕ→F×ℕ
  | 0 => (1,0)
  | b+1 =>
    let old := powers a b
    ((old.1*old.1)*a,old.2+2)

theorem powers_exact [Monoid F] (a : F) (b : ℕ) :
    powers a b=(a^(2^b-1),2*b) := by
  induction b with
  | zero => simp [powers]
  | succ b ih =>
    have pos := Nat.two_pow_pos b
    have ex : 2^(b+1)-1=(2^b-1)+(2^b-1)+1 := by rw [pow_succ]; omega
    rw [powers,ih]
    apply Prod.ext
    · change a^(2^b-1)*a^(2^b-1)*a=a^(2^(b+1)-1)
      rw [ex,pow_add,pow_add,pow_one]
    · change 2*b+2=2*(b+1)
      omega

def comparePair [Semiring F] (b : ℕ) (x y : F) : F×ℕ :=
  let v := powers (x+y) b
  (1+v.1,v.2+2)

theorem compare_exact [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (b : ℕ)
    (card : Fintype.card F=2^b) (x y : F) :
    comparePair b x y=(if x=y then 1 else 0,2*b+2) := by
  have cardGt := Fintype.one_lt_card (α:=F)
  have nz : 2^b-1≠0 := by omega
  rw [comparePair,powers_exact]
  by_cases h : x=y
  · subst y
    simp [CharTwo.add_self_eq_zero,nz]
  · have xy : x+y≠0 := mt CharTwo.add_eq_zero.mp h
    have e := FiniteField.pow_card_sub_one_eq_one (x+y) xy
    rw [card] at e
    simp [h,e,CharTwo.add_self_eq_zero]

theorem expand [CommSemiring R] [CharP R 2] (X Y : R) (b : ℕ) :
    (X+Y)^(2^b-1)=∑j∈Finset.range (2^b),X^j*Y^(2^b-1-j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    let m := 2^b
    have positive : 0<m := Nat.two_pow_pos b
    have twice : 2^(b+1)=m+m := by simp [m,pow_succ,Nat.mul_two]
    have split : m+m-1=(m-1)+m := by omega
    rw [twice,split,pow_add,ih,show (X+Y)^m=X^m+Y^m from add_pow_char_pow X Y 2 b,mul_add,
      Finset.sum_mul,Finset.sum_mul,Finset.sum_range_add,add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have lt := Finset.mem_range.mp hi
      change X^i*Y^(m-1-i)*Y^m=X^i*Y^(m-1+m-i)
      rw [mul_assoc,←pow_add]
      congr 2
      omega
    · apply Finset.sum_congr rfl
      intro i hi
      have lt := Finset.mem_range.mp hi
      change X^i*Y^(m-1-i)*X^m=X^(m+i)*Y^(m-1+m-(m+i))
      rw [pow_add]
      have diff : m-1+m-(m+i)=m-1-i := by omega
      rw [diff]
      ac_rfl

noncomputable def bivariate (F : Type) [CommSemiring F] (b : ℕ) : Polynomial (Polynomial F) :=
  (X+C X)^(2^b-1)

theorem coefficient [Field F] [CharP F 2] (b i : ℕ) (hi : i<2^b) :
    (bivariate F b).coeff i=X^(2^b-1-i) := by
  rw [bivariate,expand,Polynomial.finset_sum_coeff]
  have term (j : ℕ) :
      (((X : Polynomial (Polynomial F))^j*(C X)^(2^b-1-j)).coeff i)=
        if j=i then X^(2^b-1-j) else 0 := by
    rw [←map_pow,mul_comm,C_mul_X_pow_eq_monomial,coeff_monomial]
  simp only [term]
  simp [hi]

theorem monomials [Field F] [CharP F 2] (b i j : ℕ) :
    ((bivariate F b).coeff i).coeff j =
      if i<2^b ∧ j=2^b-1-i then 1 else 0 := by
  by_cases hi : i<2^b
  · rw [coefficient b i hi,coeff_X_pow]
    simp [hi]
  · rw [bivariate,expand,Polynomial.finset_sum_coeff]
    have zero : (∑k∈Finset.range (2^b),((X : Polynomial (Polynomial F))^k*(C X)^(2^b-1-k)).coeff i)=0 :=
      Finset.sum_eq_zero (fun k hk => by
        have diff : i≠k := fun h => hi (h ▸ Finset.mem_range.mp hk)
        rw [←map_pow,mul_comm,C_mul_X_pow_eq_monomial,coeff_monomial]
        simp [Ne.symm diff])
    simp [zero,hi]

end Paper7.CircuitBlocks.Channels
#print axioms Paper7.CircuitBlocks.Channels.compare_exact
#print axioms Paper7.CircuitBlocks.Channels.monomials
