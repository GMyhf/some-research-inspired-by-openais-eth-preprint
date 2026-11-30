import Paper7.MainParityEvaluation

/-! AL5's discrepancy is a literal family in the original large-input
regime, with two single-variable monomials and all declared bits marked.
The tracked coefficient sum is the actual printed integer, not an
arbitrary polynomial agreeing only modulo the output precision. -/

namespace Paper7.MainParity
open scoped BigOperators Polynomial
open Polynomial MvPolynomial

theorem retain_track (d : ℕ) (y : ℤ) : retain (d+1) (track d y)=(printed d).eval y := by
  rw [←track_eval]
  conv_rhs => rw [track,eval_finset_sum]
  unfold retain
  apply Finset.sum_congr rfl
  intro j hj
  rw [track_coeff,if_pos (Finset.mem_range.mp hj)]
  simp

theorem printed_two_negative (d : ℕ) (even : Even d) :
    (printed d).eval 2 = -∑j∈Finset.range (d+1), ((d+j).choose j : ℤ)*2^j ∧
    (printed d).eval 2 < 0 := by
  have sign : ((-1 : ℤ)^(d+1)) = -1 := by
    rw [pow_succ,even.neg_one_pow]
    norm_num
  have value : (printed d).eval 2 = -∑j∈Finset.range (d+1), ((d+j).choose j : ℤ)*2^j := by
    rw [printed_formula]
    norm_num only [show (1-2 : ℤ) = -1 from by norm_num,sign,neg_one_mul]
  have pos : (0 : ℤ)<∑j∈Finset.range (d+1), ((d+j).choose j : ℤ)*2^j := by
    apply Finset.sum_pos'
    · intro j _; positivity
    · exact ⟨0,Finset.mem_range.mpr (by omega),by simp⟩
  exact ⟨value,by rw [value]; omega⟩

namespace LiteralFailure

def first (n : ℕ) : Fin (n+2) := ⟨0,by omega⟩
def second (n : ℕ) : Fin (n+2) := ⟨1,by omega⟩
def terms (n : ℕ) : List (Finset (Fin (n+2))) := [{first n},{second n}]
def support (n : ℕ) : Finset (Fin (n+2)) := {first n,second n}
def sample (n : ℕ) (v : Fin (n+2)) : Bool := decide (v∈support n)
def row (n : ℕ) (x : Fin (n+2)→Bool) (_ : Unit) : ℤ :=
  monomialCount (terms n) (Finset.univ.filter (fun v => x v=true))

theorem distinct (n : ℕ) : first n≠second n := by
  intro h
  have := congrArg Fin.val h
  simp [first,second] at this

theorem source_size (n : ℕ) : (terms n).length=2 ∧
    (∀S∈terms n,S.card=1) ∧ (support n).card=2 := by
  simp [terms,support,distinct]

theorem actual_count (n : ℕ) (u : Unit) : row n (sample n) u=2 := by
  simp [row,monomialCount,terms,sample,support]

theorem actual_equation (n : ℕ) :
    MvPolynomial.eval (MainDifferences.point (support n)) (equation (terms n))=2 := by
  rw [equation_bits]
  simp [monomialCount,terms,support]

theorem full_coefficient (n d : ℕ) :
    coeff (MainMarks.exponent (sample n))
      (MainMarks.formal (fun x : Fin (n+2)→Bool => x) (MainMarks.printedWeight d (row n))) =
        (printed d).eval 2 := by
  rw [MainMarks.named_coeff]
  simp only [Finset.filter_eq',Finset.mem_univ,if_true,Finset.sum_singleton]
  simp only [MainMarks.printedWeight,Fintype.prod_unique,actual_count]
  exact retain_track d 2

theorem exact_coefficient (n : ℕ) :
    coeff (MainMarks.exponent (sample n))
      (MainMarks.formal (fun x : Fin (n+2)→Bool => x) (MainMarks.accepts (row n))) = 1 := by
  rw [MainMarks.named_coeff]
  simp only [Finset.filter_eq',Finset.mem_univ,if_true,Finset.sum_singleton]
  simp [MainMarks.accepts,actual_count]

/-- Here the source's precision is exactly the declared variable count
plus one. Every even declared size at least two is represented. -/
theorem literal_discrepancy (n : ℕ) (even : Even (n+2)) :
    coeff (MainMarks.exponent (sample n))
      (MainMarks.formal (fun x : Fin (n+2)→Bool => x) (MainMarks.printedWeight (n+2) (row n))) < 0 ∧
    coeff (MainMarks.exponent (sample n))
      (MainMarks.formal (fun x : Fin (n+2)→Bool => x) (MainMarks.accepts (row n))) = 1 := by
  rw [full_coefficient]
  exact ⟨(printed_two_negative (n+2) even).2,exact_coefficient n⟩

end LiteralFailure
end Paper7.MainParity

#print axioms Paper7.MainParity.printed_two_negative
#print axioms Paper7.MainParity.LiteralFailure.literal_discrepancy
