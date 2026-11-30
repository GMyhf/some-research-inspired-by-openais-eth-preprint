import Paper7.NormalBarrierBinaryModulusArithmetic
import Mathlib.RingTheory.Trace.Defs

/-! Compute the absolute binary trace from the actual diagonal of the
multiplication operator in the monomial word basis. -/

namespace Paper7.NormalBarrier.BinaryModulus
open QuadraticVerifier Polynomial QuotientRecovery.BinaryBasis QuotientRecovery
open scoped BigOperators

noncomputable def wordBasis (m : Row (d+1)) := (Pi.basisFun F (Fin (d+1))).map (chart m)

theorem basis_unit (m : Row (d+1)) (i : Fin (d+1)) :
    wordBasis m i=decode m (packed (unit i)) := by
  rw [wordBasis,Module.Basis.map_apply,←unit_eq]
  exact chart_packed .. 

theorem basis_coord (m a : Row (d+1)) (i : Fin (d+1)) :
    (wordBasis m).repr (decode m a) i=entry a i := by
  rw [←chart_word m a]
  change (Pi.basisFun F (Fin (d+1))).repr ((chart m).symm ((chart m) (entry a))) i=entry a i
  simp

def traceLoop (m a : Row (d+1)) : List (Fin (d+1)) → F × ℕ × ℕ
  | [] => (0,0,0)
  | i::is =>
    let z := multiply m a (packed (unit i))
    let t := traceLoop m a is
    (entry z.1 i+t.1,z.2.1+t.2.1,z.2.2+t.2.2)

theorem traceLoop_exact (m a : Row (d+1)) (is : List (Fin (d+1))) :
    (traceLoop m a is).1=(is.map (fun i => (wordBasis m).repr (decode m a*wordBasis m i) i)).sum ∧
    (traceLoop m a is).2.1=is.length*(d+1) ∧ (traceLoop m a is).2.2≤ is.length*(d+1) := by
  induction is with
  | nil => exact ⟨rfl,by simp [traceLoop],by simp [traceLoop]⟩
  | cons i is ih =>
    obtain ⟨prod,shifts,adds⟩ := multiply_exact m a (packed (unit i))
    have value : entry (multiply m a (packed (unit i))).1 i=(wordBasis m).repr (decode m a*wordBasis m i) i := by
      rw [basis_unit,←prod,basis_coord]
    simp only [traceLoop,shifts,value,List.map_cons,List.sum_cons,ih.1,ih.2.1,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega,by have := ih.2.2; omega⟩

def traceWord (m a : Row (d+1)) := traceLoop m a (List.finRange (d+1))

theorem trace_exact (m a : Row (d+1)) :
    (traceWord m a).1=Algebra.trace F (AdjoinRoot (divisor m)) (decode m a) ∧
    (traceWord m a).2.1=(d+1)^2 ∧ (traceWord m a).2.2≤(d+1)^2 := by
  obtain ⟨val,shifts,adds⟩ := traceLoop_exact m a (List.finRange (d+1))
  refine ⟨val.trans ?_,by simpa [traceWord,sq] using shifts,by simpa [traceWord,sq] using adds⟩
  rw [Algebra.trace_eq_matrix_trace (wordBasis m)]
  simp only [Matrix.trace,Matrix.diag,Algebra.leftMulMatrix_eq_repr_mul]
  rw [←List.ofFn_eq_map,Fin.sum_ofFn]

def oneWord (d : ℕ) : Row (d+1) := packed (unit 0)

theorem one_word (d : ℕ) : polyWord (oneWord d)=1 := by
  ext i
  by_cases h : i<d+1
  · simp [polyWord,oneWord,fromFn_coeff_low _ h,entry_packed,unit,coeff_one]
  · have z : i≠0 := by omega
    simp [polyWord,fromFn_coeff_high _ (Nat.le_of_not_gt h),coeff_one,z]

def power (m b : Row (d+1)) : ℕ → Row (d+1) × ℕ
  | 0 => (oneWord _,0)
  | j+1 =>
    let last := power m b j
    let p := multiply m last.1 b
    (p.1,last.2+p.2.1)

theorem power_exact (m b : Row (d+1)) (j : ℕ) :
    decode m (power m b j).1=(decode m b)^j ∧ (power m b j).2=j*(d+1) := by
  induction j with
  | zero => simp [power,decode,one_word]
  | succ n ih =>
    obtain ⟨val,shifts,_⟩ := multiply_exact m (power m b n).1 b
    simp only [power,val,shifts,ih.1,ih.2,pow_succ,Nat.succ_mul,true_and]

def traceBit (m b a : Row (d+1)) (j : ℕ) : F × ℕ :=
  let p := power m b j
  let v := multiply m a p.1
  let t := traceWord m v.1
  (t.1,p.2+v.2.1+t.2.1)

theorem traceBit_exact (m b a : Row (d+1)) (j : ℕ) :
    (traceBit m b a j).1=Algebra.trace F (AdjoinRoot (divisor m)) (decode m a*(decode m b)^j) ∧
    (traceBit m b a j).2=(j+1)*(d+1)+(d+1)^2 := by
  obtain ⟨pw,ps⟩ := power_exact m b j
  obtain ⟨mul,ms,_⟩ := multiply_exact m a (power m b j).1
  obtain ⟨tr,ts,_⟩ := trace_exact m (multiply m a (power m b j).1).1
  simp only [traceBit,tr,mul,pw,ps,ms,ts,Nat.succ_mul,true_and]

end Paper7.NormalBarrier.BinaryModulus

#print axioms Paper7.NormalBarrier.BinaryModulus.trace_exact
#print axioms Paper7.NormalBarrier.BinaryModulus.traceBit_exact
