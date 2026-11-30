import Paper7.NativeMersenneCopies
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Exact coefficients of the selected rows, and why every pinned-zero
row contributes only its constant at the selected total degree. -/
noncomputable section
namespace Paper7.NativeMersenne
open MvPolynomial Finset
open scoped BigOperators
variable {I Z R:Type*} [Fintype I] [Fintype Z] [DecidableEq Z] [CommSemiring R]

def histogram (col:I→Z):Z→₀ℕ:=∑i,Finsupp.single (col i) 1
def linearRows (A:I→Z→R):MvPolynomial Z R:=∏i,∑b,C (A i b)*X b

omit [Fintype Z] in
theorem histogram_count (col:I→Z) (b:Z):histogram col b=countOf col b:=by
  classical
  simp only [histogram,Finsupp.finset_sum_apply,Finsupp.single_apply,countOf,Fintype.card_subtype]
  simp only [Finset.card_filter,eq_comm]

omit [Fintype Z] [DecidableEq Z] in
theorem histogram_degree (col:I→Z):(histogram col).degree=Fintype.card I:=by
  classical
  have aux(s:Finset I):(∑i∈s,Finsupp.single (col i) 1).degree=s.card:=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert i s hi ih=>simp [hi,ih,add_comm]
  exact (aux univ).trans Finset.card_univ

omit [Fintype Z] in
theorem histogram_eq_iff (f col:I→Z):histogram f=histogram col↔countOf f=countOf col:=by
  constructor
  · intro h;funext b;rw [←histogram_count,←histogram_count,h]
  · intro h;ext b;simpa only [histogram_count] using congrFun h b

omit [Fintype Z] [DecidableEq Z] in
theorem monomial_choices (f:I→Z) (A:I→Z→R):
    (∏i,C (A i (f i))*X (f i))=monomial (histogram f) (∏i,A i (f i)):=by
  classical
  have h(s:Finset I):(∏i∈s,C (A i (f i))*X (f i))=
      monomial (∑i∈s,Finsupp.single (f i) 1) (∏i∈s,A i (f i)):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert i s hi ih=>rw [prod_insert hi,sum_insert hi,prod_insert hi,ih,C_mul_X_eq_monomial,monomial_mul]
  exact h univ

theorem rows_coeff [DecidableEq I] (col:I→Z) (A:I→Z→R):
    coeff (histogram col) (linearRows A)=rowSum col A:=by
  classical
  rw [linearRows,Fintype.prod_sum,coeff_sum,rowSum]
  apply sum_congr rfl;intro f _
  simp only [monomial_choices,coeff_monomial,histogram_eq_iff]

omit [DecidableEq Z] in
theorem homogeneous_rows (A:I→Z→R):IsHomogeneous (linearRows A) (Fintype.card I):=by
  classical
  unfold linearRows
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using
    (IsHomogeneous.prod univ (fun i:I=>∑b:Z,C (A i b)*X b) (fun _=>1) (fun i _=>
      IsHomogeneous.sum univ (fun b:Z=>C (A i b)*X b) 1 (fun b _=>isHomogeneous_C_mul_X _ _)))

omit [Fintype Z] in
theorem lowest_product (β:Z→₀ℕ) (P Q:MvPolynomial Z R) (h:IsHomogeneous P β.degree):
    coeff β (P*Q)=coeff β P*constantCoeff Q:=by
  classical
  rw [coeff_mul];apply Finset.sum_eq_single (β,0)
  · rintro ⟨c,d⟩ mem diff
    have cd:c+d=β:=Finset.mem_antidiagonal.mp mem
    have nd:d≠0:=by rintro rfl;rw [add_zero] at cd;exact diff (by rw [cd])
    have order:=congrArg Finsupp.degree cd;rw [Finsupp.degree_add] at order
    have pos:=mt (Finsupp.degree_eq_zero_iff d).mp nd
    change coeff c P*coeff d Q=0
    rw [h.coeff_eq_zero (by omega),zero_mul]
  · intro absent;exact False.elim (absent (Finset.mem_antidiagonal.mpr (add_zero β)))

theorem pinned_rows [DecidableEq I] (col:I→Z) (A:I→Z→R) (Q:MvPolynomial Z R):
    coeff (histogram col) (linearRows A*Q)=rowSum col A*constantCoeff Q:=by
  rw [lowest_product _ _ _ (histogram_degree col ▸ homogeneous_rows A),rows_coeff]

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.pinned_rows
