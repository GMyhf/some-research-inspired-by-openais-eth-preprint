import Paper7.AlgebraMaskTransform
import Paper7.FinitePrecisionDigit
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Div

/-! G3 weighted support from the literal generating function for a
single transformed row. Every activated operand bit supplies its own
divisor X^(2^(s_i+b)), including when right words are even or zero. -/

namespace Paper7.MaskRank

open scoped BigOperators Matrix Polynomial
open Polynomial

def universal {r P : ℕ} (s : Fin r→ℕ) (d : ℕ) : Matrix (Mask r P) (Mask r P) F₂ :=
  fun x y => ((count s x y).choose d : ℕ)

theorem bit_is_universal {r P : ℕ} (s : Fin r→ℕ) (j : ℕ) (u v : DistributedBit.Words r P) :
    ((DistributedBit.answer s j u v).toNat : F₂) = universal s (2^j) (digits u) (digits v) := by
  let n := DistributedBit.count s u v
  have he : count s (digits u) (digits v)=n := by simp [count,n,DistributedBit.count,numeric_digits]
  unfold universal
  rw [he]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  exact (Paper7.FinitePrecision.choose_power_two_digit n j).symm

private theorem factor_dvd (w n : ℕ) : (X : F₂[X])^(2^w) ∣ 1+(1+X)^(2^w*n) := by
  let Y := (X : F₂[X])^(2^w)
  have hx : ((1:F₂[X])+X)^(2^w)=1+Y := by rw [add_pow_char_pow]; simp [Y]
  rw [pow_mul,hx]
  have hd := sub_dvd_pow_sub_pow (1+Y) (1:F₂[X]) n
  rw [add_sub_cancel_left,one_pow,CharTwo.sub_eq_add,add_comm _ 1] at hd
  exact hd

private theorem polynomial_row {r P : ℕ} (s : Fin r→ℕ) (a v : Mask r P) :
    (∑ x∈a.powerset, (1+(X : F₂[X]))^count s x v)=
      ∏ib∈a,(1+(1+X)^(2^(s ib.1+ib.2.val)*numeric v ib.1)) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.prod_pow_eq_pow_sum,←weighted_sum]; rfl

theorem row_cutoff {r P : ℕ} (s : Fin r→ℕ) (d : ℕ) (a v : Mask r P) (hh : d<cost s a) :
    (zeta (Fin r×Fin P)*universal (P:=P) s d) a v=0 := by
  let f (x : Mask r P) := (1+(X : F₂[X]))^count s x v
  have hdiv : (X:F₂[X])^cost s a ∣ ∑x∈a.powerset,f x := by
    unfold f
    rw [polynomial_row,cost,←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro ib _
    exact factor_dvd _ _
  have hc := (Polynomial.X_pow_dvd_iff.mp hdiv) d hh
  rw [left_sum]
  simpa only [f,Polynomial.finset_sum_coeff,coeff_one_add_X_pow,universal] using hc

def admissible {r P : ℕ} (s : Fin r→ℕ) (d : ℕ) (a : Mask r P) : Prop := a≠∅ ∧ cost s a≤d

theorem transformed_support {r P : ℕ} (s : Fin r→ℕ) (d : ℕ) (hd : 0<d) (a b : Mask r P) :
    (¬admissible s d a ∨ ¬admissible s d b) → transform (universal s d) a b=0 := by
  classical
  have hleft (u v : Mask r P) (h : ¬admissible s d u) : transform (universal s d) u v=0 := by
    by_cases hu : u=∅
    · subst u
      rw [transform_formula]
      simp [universal,count,numeric,Nat.choose_eq_zero_of_lt hd]
    · have hc : d<cost s u := lt_of_not_ge (fun hle => h ⟨hu,hle⟩)
      rw [transform,right_sum]
      exact Finset.sum_eq_zero fun v' _ => row_cutoff s d u v' hc
  have hsym : (universal (P:=P) s d)ᵀ=universal s d := by
    ext x y; simp only [universal,Matrix.transpose_apply,count]; congr 2
    apply Finset.sum_congr rfl; intro i _; ring
  have ht : (transform (universal (P:=P) s d))ᵀ=transform (universal s d) := by
    simp only [transform,Matrix.transpose_mul,Matrix.transpose_transpose,hsym,Matrix.mul_assoc]
  rintro (ha|hb)
  · exact hleft _ _ ha
  · rw [←ht]; exact hleft _ _ hb

#print axioms bit_is_universal
#print axioms row_cutoff
#print axioms transformed_support

end Paper7.MaskRank
