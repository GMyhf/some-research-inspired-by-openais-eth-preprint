import Paper7.ReadoutForsterVariation
import Paper7.ReadoutForsterSpectral

/-! Diagonal row scaling constructs the orthogonal projection and
preserves every specified strict sign. This completes the real
Hadamard sign-rank theorem used by the finite-switch decoder. -/

noncomputable section
namespace Paper7.ReadoutForster
open scoped BigOperators Matrix
open Matrix
variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I] {r:ℕ}

def weighted (U:I→Fin r→ℝ) (q:I→ℝ) : Matrix I (Fin r) ℝ := of (fun i j => Real.sqrt (q i)*U i j)

omit [DecidableEq I] [Nonempty I] in
theorem weighted_gram (U:I→Fin r→ℝ) (q:I→ℝ) (pos:∀i,0<q i) : (weighted U q)ᵀ*weighted U q=gram U q := by
  ext i j
  simp only [mul_apply,transpose_apply,weighted,of_apply,gram,Matrix.sum_apply,rowTerm,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  apply Finset.sum_congr rfl; intro k _
  conv_rhs => rw [←Real.sq_sqrt (pos k).le]
  ring

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem projection_diagonal (U:I→Fin r→ℝ) (q:I→ℝ) (pos:∀i,0<q i) (A:Matrix (Fin r) (Fin r) ℝ) (i:I) :
    (weighted U q*A⁻¹*(weighted U q)ᵀ) i i = q i*score A (U i) := by
  rw [Matrix.mul_assoc]
  simp only [mul_apply,transpose_apply,weighted,of_apply,score,mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  conv_rhs => rw [←Real.sq_sqrt (pos i).le]
  ring

theorem uniform_realization (H:I→I→ℝ) (unitSigns:∀i j,H i j=1 ∨ H i j= -1)
    (U:I→Fin r→ℝ) (B:I→Fin r→ℝ) (strict:Signs H U B) (spark:FullSpark U) (hr:0<r) (rn:r<Fintype.card I) :
    Nonempty (UniformProjection H r) := by
  classical
  obtain ⟨q,pos,gpos,leverage⟩ := equal_leverage U spark hr rn
  let W := weighted U q
  let A := gram U q
  let P := W * A⁻¹ * Wᵀ
  have gg : Wᵀ*W=A := weighted_gram U q pos
  have fix : P*W=W := by
    dsimp [P]
    rw [Matrix.mul_assoc,gg,Matrix.mul_assoc,Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr gpos.det_pos.ne'),Matrix.mul_one]
  have idem : P*P=P := by
    change P*(W*A⁻¹*Wᵀ)=_
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,fix]
  have invsym : A⁻¹ᵀ=A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using gpos.inv.isHermitian.eq
  have sym : Pᵀ=P := by simp [P,invsym,Matrix.mul_assoc]
  have prow (i:I) : ∑k,(P i k)^2=(r:ℝ)/Fintype.card I := by
    calc
      _ = (P*P) i i := by
        rw [mul_apply]
        apply Finset.sum_congr rfl; intro k _
        rw [pow_two]; congr 1; exact congrFun (congrFun sym k) i
      _ = _ := by rw [idem,show P i i=q i*score A (U i) from projection_diagonal U q pos A i,leverage]
  let R : Matrix (Fin r) I ℝ := of (fun j i => B i j)
  let Z := W*R
  have same : P*Z=Z := by dsimp [Z]; rw [←Matrix.mul_assoc,fix]
  have signed (i j:I) : 0<H i j*Z i j := by
    have bound := mul_pos (Real.sqrt_pos.mpr (pos i)) (strict i j)
    have eq : H i j*Z i j=Real.sqrt (q i)*(H i j*∑k,U i k*B j k) := by
      simp only [Z,W,R,weighted,mul_apply,of_apply,mul_assoc,←Finset.mul_sum]
      ring
    exact eq.symm ▸ bound
  have nz (i j:I) : Z i j≠0 := by intro z; have h := signed i j; rw [z,mul_zero] at h; exact (lt_irrefl 0) h
  let n (j:I) := Real.sqrt (∑i,(Z i j)^2)
  have npos (j:I) : 0<n j := Real.sqrt_pos.mpr (Finset.sum_pos (fun i _ => sq_pos_of_ne_zero (nz i j)) Finset.univ_nonempty)
  refine ⟨⟨P,(fun i j => Z i j/n j),?_,prow,?_,?_⟩⟩
  · intro i j
    simp only [←mul_div_assoc,←Finset.sum_div]
    exact congrArg (fun x:ℝ => x/n j) (congrFun (congrFun same i) j)
  · intro j
    simp only [div_pow,←Finset.sum_div]
    have eq : n j^2=∑i,(Z i j)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    rw [←eq,div_self (pow_ne_zero _ (npos j).ne')]
  · intro i j
    rcases unitSigns i j with one|neg
    · have h := signed i j; rw [one,one_mul] at h
      rw [one,one_mul,abs_of_pos (div_pos h (npos j))]
    · have h := signed i j; rw [neg,neg_one_mul] at h
      rw [neg,neg_one_mul,abs_of_neg (div_neg_of_neg_of_pos (by linarith) (npos j))]

theorem hadamard_sign_bound (H:I→I→ℝ) (orth:Orthogonal H) (unitSigns:∀i j,H i j=1 ∨ H i j= -1)
    (U:I→Fin r→ℝ) (B:I→Fin r→ℝ) (strict:Signs H U B) : Fintype.card I≤r^2 := by
  by_cases rn:r<Fintype.card I
  · have hr:0<r := by
      by_contra! zero
      have eq:r=0 := Nat.eq_zero_of_le_zero zero
      subst r
      obtain ⟨i⟩ := ‹Nonempty I›
      have bad := strict i i
      simp at bad
    obtain ⟨V,spark,good⟩ := spark_perturbation H U B strict
    obtain ⟨F⟩ := uniform_realization H unitSigns V B good spark hr rn
    exact uniform_square F orth
  · have nle := le_of_not_gt rn
    have pos := Fintype.card_pos (α := I)
    nlinarith only [nle,pos]

end Paper7.ReadoutForster

#print axioms Paper7.ReadoutForster.hadamard_sign_bound
