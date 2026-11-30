import Paper7.NormalBarrierBinaryModulusWord
import Mathlib.RingTheory.AdjoinRoot

/-! High-to-low polynomial long division on binary registers. It returns
the actual remainder word and counts register shifts. Degree comparisons
and divisibility are used only in the correctness proofs. -/

namespace Paper7.NormalBarrier.BinaryModulus
open QuadraticVerifier Polynomial
open QuotientRecovery.BinaryBasis
open scoped Polynomial

noncomputable def decode (modulus : Row (d+1)) (r : Row (d+1)) : AdjoinRoot (divisor modulus) :=
  AdjoinRoot.mk (divisor modulus) (polyWord r)

theorem decode_push (modulus r : Row (d+1)) (a : F) :
    decode modulus (push modulus r a)=
      AdjoinRoot.mk (divisor modulus) (Polynomial.X*polyWord r+C a) := by
  rw [decode,push_remainder,modByMonic_eq_sub_mul_div _ (divisor_monic _),map_sub,map_mul,
    AdjoinRoot.mk_self,zero_mul,sub_zero]

theorem fromFn_cons (n : ℕ) (v : Fin (n+1) → F) :
    fromFn (n+1) v=Polynomial.X*fromFn n (v ∘ Fin.succ)+C (v 0) := by
  ext i
  cases i with
  | zero => simp [fromFn_coeff_low]
  | succ i =>
    simp only [coeff_add,coeff_X_mul,coeff_C,if_neg (Nat.succ_ne_zero _),add_zero]
    by_cases inside : i < n
    · rw [fromFn_coeff_low _ (by omega),fromFn_coeff_low _ inside]; rfl
    · simp only [fromFn_coeff_high _ (show n+1 ≤ i+1 by omega),fromFn_coeff_high _ (show n ≤ i by omega)]

def runBits (modulus : Row (d+1)) : (n : ℕ) → (Fin n → F) → Row (d+1) → Row (d+1) × ℕ
  | 0,_,r => (r,0)
  | n+1,v,r =>
    let h := runBits modulus n (v ∘ Fin.succ) r
    (push modulus h.1 (v 0),h.2+1)

theorem runBits_exact (modulus : Row (d+1)) (n : ℕ) (v : Fin n → F) (r : Row (d+1)) :
    decode modulus (runBits modulus n v r).1=
      AdjoinRoot.mk (divisor modulus) (Polynomial.X^n*polyWord r+fromFn n v) ∧
    (runBits modulus n v r).2=n := by
  induction n with
  | zero => simp [runBits,decode,fromFn]
  | succ n ih =>
    obtain ⟨eq,cost⟩ := ih (v ∘ Fin.succ)
    refine ⟨?_,by simp only [runBits,cost]⟩
    dsimp only [runBits]
    rw [decode_push,map_add,map_mul,←decode,eq,←map_mul,←map_add,fromFn_cons,pow_succ]
    apply congrArg
    ring

def zeroWord (m : ℕ) : Row m := packed 0

theorem zero_word (m : ℕ) : polyWord (zeroWord m)=0 := by
  ext i
  by_cases inside : i < m
  · simp only [polyWord,fromFn_coeff_low _ inside,zeroWord,entry_packed,Pi.zero_apply,coeff_zero]
  · simp only [polyWord,fromFn_coeff_high _ (Nat.le_of_not_gt inside),coeff_zero]

def remainder (modulus : Row (d+1)) (num : Row k) : Row (d+1) × ℕ :=
  let top := push modulus (zeroWord (d+1)) 1
  let rr := runBits modulus k (entry num) top
  (rr.1,rr.2+1)

theorem remainder_exact (modulus : Row (d+1)) (num : Row k) :
    decode modulus (remainder modulus num).1=AdjoinRoot.mk (divisor modulus) (divisor num) ∧
    (remainder modulus num).2=k+1 := by
  let r := push modulus (zeroWord (d+1)) 1
  obtain ⟨eq,count⟩ := runBits_exact modulus k (entry num) r
  change decode modulus (runBits modulus k (entry num) r).1=_ ∧ (runBits modulus k (entry num) r).2+1=k+1
  refine ⟨eq.trans ?_,by rw [count]⟩
  have one : AdjoinRoot.mk (divisor modulus) (polyWord r)=1 := by
    change decode modulus (push modulus (zeroWord (d+1)) 1)=1
    rw [decode_push,zero_word,mul_zero,zero_add,C_1,map_one]
  rw [map_add,map_mul,one,mul_one]
  change _=AdjoinRoot.mk (divisor modulus) (Polynomial.X^k+fromFn k (entry num))
  rw [map_add]

def isZero (r : Row k) : Bool := (List.finRange k).all (fun i => entry r i=0)

theorem isZero_word (r : Row k) : isZero r=true ↔ polyWord r=0 := by
  simp only [isZero,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  constructor
  · intro all
    ext i
    by_cases inside : i < k
    · rw [polyWord,fromFn_coeff_low _ inside,all,coeff_zero]
    · rw [polyWord,fromFn_coeff_high _ (Nat.le_of_not_gt inside),coeff_zero]
  · intro h i
    have eq := congrArg (fun z : P => z.coeff i.val) h
    simpa only [polyWord,fromFn_coeff_low _ i.isLt,coeff_zero] using eq

theorem decode_zero (modulus r : Row (d+1)) : decode modulus r=0 ↔ polyWord r=0 := by
  rw [decode,AdjoinRoot.mk_eq_zero]
  constructor
  · intro divides
    by_contra nz
    have low : (polyWord r).degree<(divisor modulus).degree := by
      rw [degree_eq_natDegree (divisor_monic _).ne_zero,divisor_degree]; exact fromFn_degree_lt _
    exact (Polynomial.not_dvd_of_degree_lt nz low) divides
  · intro z; rw [z]; exact dvd_zero _

def dividesWord (modulus : Row (d+1)) (num : Row k) := isZero (remainder modulus num).1

theorem dividesWord_exact (modulus : Row (d+1)) (num : Row k) :
    dividesWord modulus num=true ↔ divisor modulus ∣ divisor num := by
  rw [dividesWord,isZero_word,←decode_zero modulus,(remainder_exact modulus num).1,AdjoinRoot.mk_eq_zero]

end Paper7.NormalBarrier.BinaryModulus

#print axioms Paper7.NormalBarrier.BinaryModulus.dividesWord_exact
#print axioms Paper7.NormalBarrier.BinaryModulus.remainder_exact
