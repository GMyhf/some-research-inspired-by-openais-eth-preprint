import Paper7.FinitePrecisionNativePackets
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! The complete polynomial deformation for arbitrary old tensor tables
on all the independent row and column assignments. At the origin it is
the true edge-identified contraction, including sparse padded packets. -/

namespace Paper7.NativeDeformation

open FinitePrecision NativeCauchy NativePackets Polynomial Finset
open scoped Polynomial BigOperators

variable {a B m : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem original_zero (o d : Word m) : (original o d).eval 0=if d=o then 1 else 0 := by
  rw [original,eval_mul,eval_C,eval_prod]
  have he (q : Word m) : ((X:ℚ[X])-C (node o q:ℚ)).eval 0=(gap o q:ℚ) := by simp [node,gap]
  simp only [he]
  by_cases hd : d=o
  · subst d; rw [if_pos rfl,←Int.cast_prod,←denominator,inv_mul_cancel₀ (by exact_mod_cast denominator_nonzero o)]
  · rw [if_neg hd,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hd,mem_univ o⟩) (show (gap o o:ℚ)=0 from by simp [gap]),mul_zero]

theorem original_degree (o d : Word m) : (original o d).natDegree≤2^m-1 := by
  rw [original]
  apply (natDegree_C_mul_le ..).trans ((natDegree_prod_le ..).trans _)
  calc
    _≤∑_q∈univ.erase d,1 := sum_le_sum (fun q _ => (natDegree_sub_le ..).trans (max_le natDegree_X_le (by simp)))
    _=_ := by simp [Word]

variable (G : Layout a B)

structure Matching (G : Layout a B) where
  mate : (k:Fin B)→Fin (G.rows k) ≃ Fin (G.cols k)
  identifies : ∀k i,G.colSlot k (mate k i)=G.rowSlot k i

theorem address_origin (M : Matching G) {k : Fin B} (i : Fin (G.rows k)) (j : Fin (G.cols k)) :
    address G i j=origin a ↔ M.mate k i=j := by
  have he := address_gap G i j
  constructor
  · intro h
    rw [h,node,gap,sub_self] at he
    apply G.col_inj k
    rw [M.identifies]
    apply Fin.ext; omega
  · rintro rfl
    rw [M.identifies,sub_self] at he
    apply ZMod.val_injective
    unfold node gap at he; omega

noncomputable def deformPoly [Algebra ℚ R] (A : Y G→R) (D : Xbits G→R) : R[X] :=
  deformation G (C ∘ A) (C ∘ D) (fun _ i j => (original (origin a) (address G i j)).map (algebraMap ℚ R))

theorem deformation_map (φ : R→+*S) (A : Y G→R) (D : Xbits G→R) (K : MatrixEntry G R) :
    φ (deformation G A D K)=deformation G (φ ∘ A) (φ ∘ D) (fun k i j => φ (K k i j)) := by
  simp only [deformation,form,map_sum,map_mul,map_prod,apply_ite φ,map_sub,map_one,map_zero,Function.comp_apply]

theorem at_point [Algebra ℚ R] (A : Y G→R) (D : Xbits G→R) (T : R) :
    (deformPoly G A D).eval T=deformation G A D
      (fun _ i j => (original (origin a) (address G i j)).eval₂ (algebraMap ℚ R) T) := by
  change (evalRingHom T) (deformation G _ _ _)=_
  rw [deformation_map]
  simp [Function.comp_def,eval_map]

def edgeSum (M : Matching G) (A : Y G→R) (D : Xbits G→R) :=
  ∑x:Xbits G,A (fun k i => x k (M.mate k i))*D x

theorem at_origin [Algebra ℚ R] (M : Matching G) (A : Y G→R) (D : Xbits G→R) :
    (deformPoly G A D).eval 0=edgeSum G M A D := by
  classical
  rw [at_point]
  let K : MatrixEntry G R := fun _ i j => if M.mate _ i=j then 1 else 0
  have e (k : Fin B) (i : Fin (G.rows k)) (j : Fin (G.cols k)) :
      (original (origin a) (address G i j)).eval₂ (algebraMap ℚ R) 0=K k i j := by
    rw [←map_zero (algebraMap ℚ R),eval₂_at_apply,original_zero]
    simp [K,address_origin G M,apply_ite (algebraMap ℚ R)]
  simp_rw [e]
  have fs (k : Fin B) (x : Fin (G.cols k)→Bool) (i : Fin (G.rows k)) :
      form G K k x i=if x (M.mate k i) then 1 else 0 := by
    unfold form; rw [sum_eq_single (M.mate k i)]
    · simp [K]
    · intro j _ h; simp [K,Ne.symm h]
    · simp
  have bit (x : Xbits G) (y : Y G) (k : Fin B) (i : Fin (G.rows k)) :
      (if y k i then form G K k (x k) i else 1-form G K k (x k) i)=
        if y k i=x k (M.mate k i) then 1 else 0 := by rw [fs]; cases y k i <;> cases x k (M.mate k i) <;> simp
  unfold deformation edgeSum
  simp_rw [bit]
  apply sum_congr rfl; intro x _
  let y₀ : Y G := fun k i => x k (M.mate k i)
  rw [sum_eq_single y₀]
  · simp [y₀]
  · intro y _ hy
    obtain ⟨k,i,hd⟩ : ∃k i,y k i≠x k (M.mate k i) := by
      by_contra! h; exact hy (funext (fun k => funext (h k)))
    rw [prod_eq_zero (mem_univ k) (prod_eq_zero (mem_univ i) (if_neg hd)),mul_zero]
  · simp

theorem degree [Algebra ℚ R] (A : Y G→R) (D : Xbits G→R) :
    (deformPoly G A D).natDegree≤wires G*(2^(a+1)-1) := by
  unfold deformPoly deformation
  apply natDegree_sum_le_of_forall_le; intro x _
  apply natDegree_sum_le_of_forall_le; intro y _
  unfold Function.comp
  rw [←map_mul]
  apply (natDegree_C_mul_le ..).trans ((natDegree_prod_le ..).trans _)
  rw [wires,sum_mul]
  apply sum_le_sum; intro k _
  apply (natDegree_prod_le ..).trans
  calc
    _≤∑_i:Fin (G.rows k),(2^(a+1)-1) := by
      apply sum_le_sum; intro i _
      have formDegree : (form G (fun _ i j => (original (origin a) (address G i j)).map (algebraMap ℚ R)) k (x k) i).natDegree≤2^(a+1)-1 := by
        apply natDegree_sum_le_of_forall_le; intro j _
        split
        · exact (natDegree_map_le ..).trans (original_degree ..)
        · simp
      split
      · exact formDegree
      · exact (natDegree_sub_le ..).trans (max_le (by simp) formDegree)
    _=_ := by simp

#print axioms original_zero
#print axioms address_origin
#print axioms at_point
#print axioms at_origin
#print axioms degree

end Paper7.NativeDeformation
