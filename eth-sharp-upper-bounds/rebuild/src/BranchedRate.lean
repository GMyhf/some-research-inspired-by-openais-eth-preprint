import DensityGate
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Real.Sqrt

namespace SharpETH

noncomputable section

/-- A finite-at-zero normalization of the fixed-density exponent. -/
def sparseScale (n : ℕ) : ℝ := (n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 2))

theorem sparseScale_stretch (n m D : ℕ) (hm : m ≤ n * D) :
    sparseScale (n+m) ≤ ((D : ℝ) + 1) * sparseScale n := by
  have ha : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hl : 0 < Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_pos (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hs : Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) ≤
      Real.sqrt (Real.logb 2 (((n+m : ℕ) : ℝ) + 2)) := by
    apply Real.sqrt_le_sqrt
    apply Real.logb_le_logb_of_le (by norm_num) ha
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hb : (((n+m : ℕ) : ℝ)) ≤ ((D : ℝ) + 1) * (n : ℝ) := by
    have hm' : (m : ℝ) ≤ (n : ℝ) * (D : ℝ) := by exact_mod_cast hm
    push_cast
    nlinarith only [hm']
  unfold sparseScale
  rw [←mul_div_assoc]
  calc
    _ ≤ (((n+m : ℕ) : ℝ)) / Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hl) hs
    _ ≤ _ := div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)

theorem sparseScale_gate (n m : ℕ) (hs : chooseSparse n m = true) :
    sparseScale (n+m) ≤ ((densityBudget n : ℝ) + 1) * sparseScale n :=
  sparseScale_stretch n m (densityBudget n) ((chooseSparse_iff ..).mp hs)

theorem sparseScale_fixed (n m D : ℕ) (hD : m ≤ D*n) :
    sparseScale (n+m) ≤ ((D : ℝ) + 1) * sparseScale n :=
  sparseScale_stretch n m D (by simpa [Nat.mul_comm] using hD)

end

#print axioms sparseScale_stretch
#print axioms sparseScale_gate
#print axioms sparseScale_fixed
end SharpETH
