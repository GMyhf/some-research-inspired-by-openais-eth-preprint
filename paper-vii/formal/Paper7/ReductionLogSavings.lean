import Paper7.ReductionSubexponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The three published logarithmic savings are used as explicit
upper-bound functions. This file proves the size-change analysis;
it does not postulate a SAT algorithm or its running-time theorem. -/

noncomputable section
namespace Paper7.ReductionSavings
open Filter Asymptotics
open scoped Topology BigOperators

def weight (b : ℕ) (x : ℝ) : ℝ := |Real.log (Real.log x)|^b/Real.sqrt (Real.log x)
def exponent (b n : ℕ) : ℝ := (n:ℝ)*weight b n

theorem weight_nonneg (b : ℕ) (x : ℝ) : 0≤weight b x := by
  unfold weight;positivity

theorem weight_limit (b : ℕ) : Tendsto (fun n : ℕ=>weight b n) atTop (𝓝 0) := by
  have h:=(isLittleO_log_rpow_rpow_atTop (b:ℝ) (show (0:ℝ)<1/2 by norm_num)).norm_left
  have limit:=h.tendsto_div_nhds_zero
  have inner:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [weight,Function.comp_apply,Real.norm_eq_abs,Real.rpow_natCast,abs_pow,
    Real.sqrt_eq_rpow] using limit.comp inner

theorem weight_bounded (b : ℕ) : ∃C : ℝ,1≤C ∧ ∀n : ℕ,weight b n≤C := by
  have h:=((tendsto_order.mp (weight_limit b)).2 1 (by norm_num))
  obtain ⟨N₀,hN⟩:=eventually_atTop.mp h
  let C:=1+∑i∈Finset.range N₀,weight b i
  have sumNonneg:0≤∑i∈Finset.range N₀,weight b i:=Finset.sum_nonneg (fun i _=>weight_nonneg b i)
  refine ⟨C,by dsimp [C];linarith,fun n=>?_⟩
  by_cases large:N₀≤n
  · have lower:=hN n large;dsimp [C];linarith
  · have member:n∈Finset.range N₀:=Finset.mem_range.mpr (Nat.lt_of_not_ge large)
    have lower:=Finset.single_le_sum (fun i (_:i∈Finset.range N₀)=>weight_nonneg b i) member
    dsimp [C];linarith

theorem exponent_linear (b : ℕ) : ∃C : ℝ,1≤C ∧ ∀n : ℕ,exponent b n≤C*n := by
  obtain ⟨C,positive,bound⟩:=weight_bounded b
  refine ⟨C,positive,fun n=>?_⟩
  unfold exponent
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (bound n) (Nat.cast_nonneg n)

#print axioms weight_limit
#print axioms exponent_linear
end Paper7.ReductionSavings
