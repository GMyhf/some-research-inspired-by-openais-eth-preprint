import Paper7.MainCNFFactors
import Paper7.MainVisitBound

/-! The occurrence-three source retains all original variables and owns each
mark at its original root. Its true source incidence degree is at most 3N. -/

namespace Paper7.MainCNF
open scoped BigOperators Polynomial
open DefinitionalCNF MainGroups CNFCloning

variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]

theorem all_occurrences (L : List (V×Bool)) :
    ∑ v, L.countP (fun l => decide (l.1=v))=L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons,List.length_cons,decide_eq_true_eq,Finset.sum_add_distrib]
    rw [ih]
    simp

theorem occurrence_length (C : CNF V) (B : ℕ) (bound : ∀v,occurrences C v≤B) :
    (C.map List.length).sum≤B*Fintype.card V := by
  rw [← List.length_flatten,← all_occurrences]
  calc
    _ ≤ ∑ _v:V, B := Finset.sum_le_sum (fun v _ => bound v)
    _ = _ := by simp [Nat.mul_comm]

omit [Algebra ℚ R] in
theorem cloned_degree (C : CNF V) :
    (whole (factors (R := R) (encode C))).totalDegree≤3*Fintype.card (Clone C) :=
  (formula_degree _).trans (occurrence_length _ _ (occurrence_three C))

noncomputable def cloneWeight (C : CNF V) (w : V→Bool→R) (c : Clone C) (b : Bool) : R :=
  if c.2=0 then w c.1 b else 1

omit [DecidableEq V] [Algebra ℚ R] in
theorem owned_product (C : CNF V) (w : V→Bool→R) (x : Clone C→Bool) :
    ∏ c, cloneWeight C w c (x c) = ∏ v,w v (x (root C v)) := by
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro v _
  rw [Fin.prod_univ_succ]
  simp [cloneWeight,root]

omit [Algebra ℚ R] in
theorem cloned_value (C : CNF V) (w : V→Bool→R) :
    ∑ A, mark (cloneWeight C w) A * MvPolynomial.eval
      (fun i => MainDifferences.point A (coord (encode C) i)) (whole (factors (encode C))) =
        ∑ x:{x : V→Bool // Holds C x}, ∏ v,w v (x.val v) := by
  rw [weighted_semantics]
  simp_rw [owned_product]
  exact owned_marks C (fun p => w p.1 p.2)

theorem scan_original {T : Type} [Fintype T] [DecidableEq T] (C : CNF V) (w : V→Bool→R)
    (points : T→ℚ) (ht : Function.Injective points)
    (L : T→Layout (Clone C) (Fin (encode C).length)) (q b : ℕ)
    (row : (Σ f,Inputs (encode C) f)→Clone C→Polynomial ℚ)
    (restore : ∀ i v, (row i v).eval 0 = if v=coord (encode C) i then 1 else 0)
    (degree : ∀i v, (row i v).natDegree≤b) (kernel : ∀k,ValidKernel (L k) row (points k))
    (capacity : (3*Fintype.card (Clone C))*b < Fintype.card T*(q+1)) :
    (∑ x:{x : V→Bool // Holds C x}, ∏ v,w v (x.val v)) =
      ∑ k, ∑ j : Fin (q+1), algebraMap ℚ R (MainHermite.weight points ht (q+1) k j) *
        MainReconstruction.readJet (q+1) j
          (MainReconstruction.node (L k) q row (points k) (factors (encode C)) (cloneWeight C w)) := by
  rw [← cloned_value]
  exact MainReconstruction.exact points ht L q b row _ restore degree kernel _ _
    ((Nat.mul_le_mul_right _ (cloned_degree C)).trans_lt capacity)

end Paper7.MainCNF

#print axioms Paper7.MainCNF.cloned_degree
#print axioms Paper7.MainCNF.cloned_value
#print axioms Paper7.MainCNF.scan_original
