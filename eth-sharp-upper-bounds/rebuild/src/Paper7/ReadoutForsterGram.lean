import Paper7.ReadoutForsterPerturbation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.StarOrdered

/-! The determinant of a positive weighted row Gram matrix bounds
every full minor times the product of its row weights. The proof
adds the unused rows one at a time with the matrix determinant lemma. -/

noncomputable section
namespace Paper7.ReadoutForster
open scoped BigOperators Matrix
open Matrix
variable {I:Type*} [Fintype I] {r:ℕ}

def rowTerm (v:Fin r→ℝ) (a:ℝ) : Matrix (Fin r) (Fin r) ℝ := a • vecMulVec v v

def gram (U:I→Fin r→ℝ) (q:I→ℝ) : Matrix (Fin r) (Fin r) ℝ := ∑i,rowTerm (U i) (q i)

def score (A:Matrix (Fin r) (Fin r) ℝ) (v:Fin r→ℝ) := v ⬝ᵥ (A⁻¹ *ᵥ v)

theorem row_update (A:Matrix (Fin r) (Fin r) ℝ) (pos:A.PosDef) (v:Fin r→ℝ) (c:ℝ) :
    (A+rowTerm v c).det=A.det*(1+c*score A v) := by
  have expand : rowTerm v c=replicateCol Unit v * replicateRow Unit (c • v) := by
    rw [←vecMulVec_eq,vecMulVec_smul,rowTerm]
  rw [expand,det_add_replicateCol_mul_replicateRow ((isUnit_iff_isUnit_det A).mp pos.isUnit),
    det_unique (1 + replicateRow Unit (c • v) * A⁻¹ * replicateCol Unit v),
    Matrix.add_apply,Matrix.one_apply_eq,Matrix.mul_assoc,←replicateCol_mulVec,
    replicateRow_mul_replicateCol_apply,smul_dotProduct,smul_eq_mul]
  rfl

theorem score_nonnegative (A:Matrix (Fin r) (Fin r) ℝ) (pos:A.PosDef) (v:Fin r→ℝ) : 0≤score A v := by
  simpa [score] using pos.inv.posSemidef.2 v

theorem row_nonnegative (v:Fin r→ℝ) (c:ℝ) (hc:0≤c) : (rowTerm v c).PosSemidef := by
  have base : (vecMulVec v v).PosSemidef := by simpa using posSemidef_vecMulVec_self_star v
  exact base.smul hc

omit [Fintype I] in
theorem add_rows [DecidableEq I] (U:I→Fin r→ℝ) (q:I→ℝ) (pos:∀i,0<q i)
    (A:Matrix (Fin r) (Fin r) ℝ) (hp:A.PosDef) (s:Finset I) :
    (A+∑i∈s,rowTerm (U i) (q i)).PosDef ∧ A.det≤(A+∑i∈s,rowTerm (U i) (q i)).det := by
  induction s using Finset.induction_on with
  | empty => simpa using hp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm (rowTerm (U i) (q i)),←add_assoc]
    let B := A+∑i∈s,rowTerm (U i) (q i)
    refine ⟨ih.1.add_posSemidef (row_nonnegative _ _ (pos i).le),ih.2.trans ?_⟩
    change B.det≤(B+rowTerm (U i) (q i)).det
    rw [row_update B ih.1]
    have h := mul_nonneg (pos i).le (score_nonnegative B ih.1 (U i))
    nlinarith only [h,ih.1.det_pos]

omit [Fintype I] in
theorem partial_gram (U:I→Fin r→ℝ) (q:I→ℝ) (s:Fin r↪I) :
    (∑i:Fin r,rowTerm (U (s i)) (q (s i)))=
    (submatrix U s)ᵀ * diagonal (fun i => q (s i)) * (submatrix U s) := by
  ext a b
  rw [mul_apply]
  simp only [Matrix.sum_apply,rowTerm,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    mul_diagonal,transpose_apply,submatrix,of_apply]
  apply Finset.sum_congr rfl; intro k _; ring

theorem minor_gram (U:I→Fin r→ℝ) (q:I→ℝ) (s:Fin r↪I) (pos:∀i,0<q i) (spark:FullSpark U) :
    (gram U q).PosDef ∧ (submatrix U s).det^2*(∏j,q (s j))≤(gram U q).det := by
  classical
  let A := ∑i:Fin r,rowTerm (U (s i)) (q (s i))
  have hu : IsUnit (submatrix U s) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (spark s))
  have hp : A.PosDef := by
    dsimp [A]; rw [partial_gram]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (PosDef.diagonal (fun i => pos (s i))).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)
  have hdet : A.det=(submatrix U s).det^2*∏j,q (s j) := by
    dsimp [A]; rw [partial_gram,det_mul,det_mul,det_transpose,det_diagonal]; ring
  let T := Finset.univ.map s
  have eq : gram U q=A+∑i∈(Finset.univ\T),rowTerm (U i) (q i) := by
    dsimp [gram,A]
    have split := Finset.sum_sdiff (f := fun i => rowTerm (U i) (q i)) (Finset.subset_univ T)
    rw [←split,add_comm]
    simp only [T,Finset.sum_map]
  rw [eq,←hdet]
  exact add_rows U q pos A hp _

end Paper7.ReadoutForster

#print axioms Paper7.ReadoutForster.minor_gram
