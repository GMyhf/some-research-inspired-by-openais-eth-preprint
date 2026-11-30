import Paper7.NormalBarrierQuotientShifts
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic

/-! Binary monic polynomials are represented by their low coefficient
word; the top bit is implicit. One shift-and-XOR register update is
proved to realize the true polynomial remainder step. -/

namespace Paper7.NormalBarrier.BinaryModulus
open QuadraticVerifier Polynomial
open QuotientRecovery.BinaryBasis
open scoped Polynomial BigOperators

abbrev P := Polynomial F
noncomputable def fromFn (n : ℕ) (v : Fin n → F) : P := ∑i,monomial i.val (v i)

@[simp] theorem fromFn_coeff_low (v : Fin k → F) {i : ℕ} (hi : i < k) :
    (fromFn k v).coeff i=v ⟨i,hi⟩ := by
  rw [fromFn,finset_sum_coeff,Finset.sum_eq_single (⟨i,hi⟩ : Fin k)]
  · simp
  · intro j _ ne
    apply coeff_monomial_of_ne
    exact fun eq => ne (Fin.ext eq.symm)
  · simp

@[simp] theorem fromFn_coeff_high (v : Fin k → F) {i : ℕ} (hi : k ≤ i) : (fromFn k v).coeff i=0 := by
  rw [fromFn,finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  apply coeff_monomial_of_ne
  omega

theorem fromFn_degree_lt (v : Fin k → F) : (fromFn k v).degree < k :=
  (degree_lt_iff_coeff_zero _ _).mpr (fun _ h => fromFn_coeff_high _ h)

noncomputable def polyWord (v : Row k) : P := fromFn k (entry v)
noncomputable def divisor (v : Row k) : P := Polynomial.X^k+polyWord v

theorem divisor_monic (v : Row k) : (divisor v).Monic := monic_X_pow_add (fromFn_degree_lt _)
theorem divisor_degree (v : Row k) : (divisor v).natDegree=k := by
  have lo : (polyWord v).degree < (Polynomial.X^k:P).degree := by simpa only [degree_X_pow] using fromFn_degree_lt (entry v)
  rw [divisor,natDegree_add_eq_left_of_degree_lt lo,natDegree_X_pow]

theorem divisor_covers (p : P) (mon : p.Monic) (deg : p.natDegree=k) :
    divisor (packed (fun i : Fin k => p.coeff i))=p := by
  ext i
  by_cases less : i < k
  · simp only [divisor,polyWord,coeff_add,coeff_X_pow,fromFn_coeff_low _ less,entry_packed]
    simp [less.ne]
  · by_cases equal : i=k
    · subst i
      simp only [divisor,polyWord,coeff_add,coeff_X_pow_self,fromFn_coeff_high _ le_rfl,add_zero]
      exact mon.leadingCoeff.symm.trans (congrArg p.coeff deg)
    · have big : k < i := by omega
      rw [divisor,polyWord,coeff_add,coeff_X_pow,fromFn_coeff_high _ big.le,if_neg equal,
        coeff_eq_zero_of_natDegree_lt (deg ▸ big)]
      rfl

def shift (a : F) (r : Row (d+1)) : Row (d+1) := packed (Fin.cons a (fun j : Fin d => entry r j.castSucc))
def carry (r : Row (d+1)) := entry r (Fin.last d)

theorem shift_identity (a : F) (r : Row (d+1)) :
    Polynomial.X*polyWord r+C a=polyWord (shift a r)+C (carry r)*Polynomial.X^(d+1) := by
  ext i
  cases i with
  | zero =>
    simp [polyWord,shift,entry_packed,coeff_X_pow,Fin.cons_zero]
  | succ i =>
    simp only [coeff_add,coeff_X_mul,coeff_C,if_neg (Nat.succ_ne_zero _),add_zero,coeff_C_mul,coeff_X_pow]
    by_cases small : i < d
    · have h : i+1 < d+1 := by omega
      rw [polyWord,fromFn_coeff_low _ (by omega),polyWord,fromFn_coeff_low _ h,if_neg (by omega)]
      simp [shift,entry_packed,Fin.cons]
    · by_cases atTop : i=d
      · subst i
        simp [polyWord,carry,fromFn_coeff_low,fromFn_coeff_high]
        rfl
      · have above : d+1 ≤ i := by omega
        rw [polyWord,fromFn_coeff_high _ above,polyWord,fromFn_coeff_high _ (by omega),if_neg (by omega)]
        simp

def push (modulus r : Row (d+1)) (a : F) : Row (d+1) :=
  let overflow := carry r
  let shifted := shift a r
  packed (fun i => entry shifted i+overflow*entry modulus i)

theorem push_word (modulus r : Row (d+1)) (a : F) :
    polyWord (push modulus r a)=polyWord (shift a r)+C (carry r)*polyWord modulus := by
  ext i
  simp only [coeff_add,coeff_C_mul]
  by_cases within : i < d+1
  · simp [polyWord,push,within,entry_packed]
  · simp [polyWord,fromFn_coeff_high _ (Nat.le_of_not_gt within)]

theorem push_remainder (modulus r : Row (d+1)) (a : F) :
    polyWord (push modulus r a)= (Polynomial.X*polyWord r+C a) %ₘ divisor modulus := by
  let g := divisor modulus
  have divides : g ∣ (Polynomial.X*polyWord r+C a)-polyWord (push modulus r a) := by
    refine ⟨C (carry r),?_⟩
    rw [shift_identity,push_word]
    have two : C (carry r)*polyWord modulus+C (carry r)*polyWord modulus=0 := CharTwo.add_self_eq_zero _
    dsimp [g,divisor]
    linear_combination -two
  have rem := modByMonic_eq_of_dvd_sub (divisor_monic modulus) divides
  have low : (polyWord (push modulus r a)).degree < (divisor modulus).degree := by
    rw [degree_eq_natDegree (divisor_monic modulus).ne_zero,divisor_degree]
    exact fromFn_degree_lt _
  exact ((modByMonic_eq_self_iff (divisor_monic modulus)).mpr low).symm.trans rem.symm

end Paper7.NormalBarrier.BinaryModulus

#print axioms Paper7.NormalBarrier.BinaryModulus.divisor_covers
#print axioms Paper7.NormalBarrier.BinaryModulus.push_remainder
