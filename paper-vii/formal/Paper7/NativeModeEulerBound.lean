import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A finite, uniform Euler-product bound for arbitrarily many positive
mode weights. Both the variable count per weight and the cutoff remain
free parameters. -/
noncomputable section
namespace Paper7.NativeModeCount
open Finset Real Filter
open scoped BigOperators Topology

theorem geom_upper (r:ℝ) (pos:0≤r) (small:r<1) (L:ℕ):
    (∑j∈range L,r^(j+1))≤r/(1-r):=by
  have hs:=hasSum_geometric_of_lt_one pos small
  calc
    _=r*(∑j∈range L,r^j):=by rw [Finset.mul_sum];simp only [pow_succ']
    _≤r*((1-r)⁻¹):=mul_le_mul_of_nonneg_left ((hs.summable.sum_le_tsum (range L) (fun j _=>pow_nonneg pos j)).trans_eq hs.tsum_eq) pos
    _=r/(1-r):=rfl

theorem reciprocal_squares (N:ℕ):(∑j∈range N,1/((j:ℝ)+1)^2)≤2:=by
  have exactBound (n:ℕ):(∑j∈range (n+1),1/((j:ℝ)+1)^2)≤2-1/((n:ℝ)+1):=by
    induction n with
    | zero=>norm_num
    | succ n ih=>
      rw [Finset.sum_range_succ];push_cast
      have h:1/((n:ℝ)+1+1)^2≤1/((n:ℝ)+1)-1/((n:ℝ)+1+1):=by
        have p:0<(n:ℝ)+1:=by positivity
        have q:0<(n:ℝ)+1+1:=by positivity
        field_simp;nlinarith
      linarith
  cases N with
  | zero=>simp
  | succ n=>exact (exactBound n).trans (sub_le_self _ (by positivity))

theorem grid_mass (b:ℝ) (positive:0<b) (L m:ℕ):
    (∑j∈range L,(Real.exp (-b*(j+1)))^(m+1)/((m:ℝ)+1))≤b⁻¹/((m:ℝ)+1)^2:=by
  let x:ℝ:=b*((m:ℝ)+1)
  have xp:0<x:=by dsimp [x];positivity
  let r:=Real.exp (-x)
  have rp:0<r:=Real.exp_pos _;have rl:r<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have pow_ (j:ℕ):(Real.exp (-b*((j:ℝ)+1)))^(m+1)=r^(j+1):=by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul];push_cast;congr 1;dsimp [x];ring
  simp_rw [pow_];rw [←Finset.sum_div]
  have base:r/(1-r)≤1/x:=by
    have ex:1+x≤Real.exp x:=by linarith [Real.add_one_le_exp x]
    have e:r*Real.exp x=1:=by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    have gap:r*x≤1-r:=by nlinarith [mul_le_mul_of_nonneg_left ex rp.le]
    apply (div_le_div_iff₀ (by linarith) xp).mpr;simpa only [one_mul] using gap
  apply (div_le_div_of_nonneg_right ((geom_upper r rp.le rl L).trans base) (by positivity)).trans
  apply le_of_eq;dsimp [x];field_simp

theorem log_product (b:ℝ) (positive:0<b) (L:ℕ):
    (∑j∈range L,-Real.log (1-Real.exp (-b*(j+1))))≤2/b:=by
  let f (j m:ℕ):ℝ:=(Real.exp (-b*(j+1)))^(m+1)/(m+1)
  have each (j:ℕ):HasSum (f j) (-Real.log (1-Real.exp (-b*(j+1)))):=by
    apply Real.hasSum_pow_div_log_of_abs_lt_one;rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr positive) (by positivity)
  have all_:=hasSum_sum (s:=Finset.range L) (f:=f) (fun j _=>each j)
  apply le_of_tendsto_of_tendsto' all_.tendsto_sum_nat tendsto_const_nhds
  intro N;dsimp only [f]
  calc
    _≤∑m∈range N,b⁻¹/((m:ℝ)+1)^2:=Finset.sum_le_sum (fun m _=>grid_mass b positive L m)
    _=b⁻¹*(∑m∈range N,1/((m:ℝ)+1)^2):=by rw [Finset.mul_sum];simp only [div_eq_mul_inv,one_mul]
    _≤b⁻¹*2:=mul_le_mul_of_nonneg_left (reciprocal_squares N) (inv_nonneg.mpr positive.le)
    _=2/b:=by ring

end Paper7.NativeModeCount
#print axioms Paper7.NativeModeCount.log_product
