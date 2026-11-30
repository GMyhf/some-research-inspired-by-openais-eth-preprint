import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exact Hadamard exponent in the effective N7 determinant budget.
The distinguished evaluation row contains integers of absolute value at
most one; only the remaining r rows pay the circuit coefficient height. -/

namespace Paper7.NativeMinor

open Finset Matrix Module Real
open scoped BigOperators Matrix

theorem hadamard (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det|≤∏i,Real.sqrt (∑j,(M i j)^2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let o := b.toBasis.orientation
  letI : Fact (finrank ℝ E=n) := ⟨by simp [E]⟩
  let v (i : Fin n) : E := WithLp.toLp 2 (M i)
  have h := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust b rfl,Module.Basis.det_apply] at h
  have mat : b.toBasis.toMatrix v=Mᵀ := by ext i j; rfl
  rw [mat,Matrix.det_transpose] at h
  apply h.trans_eq
  apply prod_congr rfl
  intro i _
  simp [v,EuclideanSpace.norm_eq,Real.norm_eq_abs]

private theorem row_bound {n : ℕ} (v : Fin n→ℝ) {B : ℝ} (hB : 0≤B) (h : ∀j,|v j|≤B) :
    Real.sqrt (∑j,(v j)^2) ≤ Real.sqrt n*B := by
  have hh : (∑j,(v j)^2)≤∑_j : Fin n,B^2 := by
    apply sum_le_sum; intro j _
    exact (sq_le_sq).mpr (by simpa [abs_of_nonneg hB] using h j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  apply (Real.sqrt_le_sqrt hh).trans_eq
  rw [Real.sqrt_mul (Nat.cast_nonneg n),Real.sqrt_sq hB]

theorem valuation_height {r B : ℕ} (M : Matrix (Fin (r+1)) (Fin (r+1)) ℤ) (hM : M.det≠0)
    (top : ∀j,(M 0 j).natAbs≤1) (rows : ∀i : Fin r,∀j,(M i.succ j).natAbs≤2^B) :
    (padicValInt 2 M.det:ℝ)≤(r:ℝ)*B+((r+1:ℕ):ℝ)/2*Real.logb 2 (r+1:ℕ) := by
  let N := r+1
  let A := Matrix.map M (Int.castRingHom ℝ)
  let H (i : Fin (r+1)) : ℝ := Fin.cases 1 (fun _ => (2:ℝ)^B) i
  have hH (i : Fin (r+1)) : 0≤H i := Fin.cases (by change 0≤(1:ℝ); norm_num) (fun _ => by change 0≤(2:ℝ)^B; positivity) i
  have hA (i : Fin (r+1)) (j : Fin (r+1)) : |A i j|≤H i := by
    refine Fin.cases ?_ (fun k => ?_) i
    · change |((M 0 j):ℝ)|≤1
      exact_mod_cast (show |M 0 j|≤1 by rw [←Int.natCast_natAbs]; exact_mod_cast top j)
    · change |((M k.succ j):ℝ)|≤(2:ℝ)^B
      exact_mod_cast (show |M k.succ j|≤(2:ℤ)^B by rw [←Int.natCast_natAbs]; exact_mod_cast rows k j)
  have d := (hadamard (r+1) A).trans (Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _)
    (fun i _ => row_bound _ (hH i) (hA i)))
  have he : (∏i : Fin (r+1),Real.sqrt (r+1:ℕ)*H i)=((Real.sqrt (r+1:ℕ))^(r+1))*((2:ℝ)^B)^r := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Fin.prod_univ_succ]
    simp [H]
  rw [he,show A.det=(M.det:ℝ) from (Int.castRingHom ℝ).map_det M |>.symm] at d
  let v := padicValInt 2 M.det
  have nat : 2^v≤M.det.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hM) (pow_padicValNat_dvd (p:=2))
  have dv : (2:ℝ)^v≤|((M.det):ℝ)| := by exact_mod_cast (show (2:ℤ)^v≤|M.det| by rw [←Int.natCast_natAbs]; exact_mod_cast nat)
  have leLog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : 0<(2:ℝ)^v) (dv.trans d)
  have pp : (0:ℝ)<(r+1:ℕ) := by positivity
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),Real.sqrt_eq_rpow,Real.logb_rpow_eq_mul_logb_of_pos pp] at leLog
  change (v:ℝ)≤_
  push_cast at leLog ⊢
  linarith

#print axioms hadamard
#print axioms valuation_height

end Paper7.NativeMinor
