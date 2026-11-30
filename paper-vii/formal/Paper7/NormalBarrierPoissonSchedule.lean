import Paper7.NormalBarrierPoissonMenus
import Paper7.NormalBarrierBalancedWitnessSchedule

/-! The exact Poisson-conditioned failure bound is small enough for
the full affine menu on the original cubic-size sample schedule. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open Finset WitnessSampling
open scoped BigOperators Classical

theorem exp_one_lt_four : Real.exp 1<4 := by
  have half : Real.exp (1/2:ℝ)<2 := by
    have h:=Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    norm_num at h
    exact h
  have combine : Real.exp 1=Real.exp (1/2:ℝ)*Real.exp (1/2:ℝ) := by rw [←Real.exp_add];norm_num
  rw [combine]
  nlinarith [Real.exp_pos (1/2:ℝ)]

theorem failure_base_nonnegative : (0:ℝ)≤1-1/(2*Real.exp 1) := by
  have one : (1:ℝ)≤Real.exp 1 := Real.one_le_exp (by norm_num)
  have small : (1:ℝ)/(2*Real.exp 1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith

theorem failure_decay (n : ℕ) : (1-1/(2*Real.exp 1))^n≤Real.exp (-(n:ℝ)/8) := by
  have chance : (1/8:ℝ)≤1/(2*Real.exp 1) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2*Real.exp 1)).mpr
    nlinarith [exp_one_lt_four]
  have bound : 1-1/(2*Real.exp 1)≤Real.exp (-(1/8:ℝ)) :=
    (show 1-1/(2*Real.exp 1)≤1-1/8 by linarith).trans (Real.one_sub_le_exp_neg _)
  have h:=pow_le_pow_left₀ failure_base_nonnegative bound n
  rw [←Real.exp_nat_mul] at h
  convert h using 1
  congr 1
  ring

theorem schedule_room (w : ℕ) (large : 256≤w) :
    (2:ℝ)^(w+w*w)*failureBound (2^prefixLength w)<1 := by
  let n:=2^prefixLength w
  let k:=w+w*w+w+3
  have source:=schedule w large
  have lower : w^3≤n := source.2.1
  have upper : n≤2^w := Nat.pow_le_pow_right (by decide : 1≤2) source.1.le
  have pref : 4*n+2≤2^(w+3) := by
    rw [pow_add]
    norm_num
    have powpos:=Nat.two_pow_pos w
    omega
  have gap : 8*(k+1)≤n := by
    apply le_trans _ lower
    dsimp only [k]
    nlinarith only [large,Nat.mul_le_mul_right (w*w) large,Nat.mul_le_mul_right w large]
  have gapR : (8:ℝ)*((k:ℝ)+1)≤(n:ℝ) := by exact_mod_cast gap
  have prefR : 4*(n:ℝ)+2≤(2:ℝ)^(w+3) := by exact_mod_cast pref
  have two : (2:ℝ)≤Real.exp 1 := by
    linarith only [Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)]
  have power : (2:ℝ)^k≤Real.exp (k:ℝ) := by
    have h:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) two k
    simpa only [←Real.exp_nat_mul,mul_one] using h
  change (2:ℝ)^(w+w*w)*((4*(n:ℝ)+2)*(1-1/(2*Real.exp 1))^n)<1
  calc
    _ ≤(2:ℝ)^(w+w*w)*((2:ℝ)^(w+3)*Real.exp (-(n:ℝ)/8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul prefR (failure_decay n)
        (pow_nonneg failure_base_nonnegative _) (by positivity)) (by positivity)
    _ =(2:ℝ)^k*Real.exp (-(n:ℝ)/8) := by rw [←mul_assoc,←pow_add];rfl
    _ ≤Real.exp (k:ℝ)*Real.exp (-(n:ℝ)/8) := mul_le_mul_of_nonneg_right power (Real.exp_nonneg _)
    _ =Real.exp ((k:ℝ)-(n:ℝ)/8) := by rw [←Real.exp_add];congr 1;ring
    _ ≤Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ <1 := Real.exp_lt_one_iff.mpr (by norm_num)

local instance (w : ℕ) : Fintype (Affine w) := Fintype.ofInjective affineCode (code_injective w)

theorem affine_room (w : ℕ) (large : 256≤w) :
    (Fintype.card (Affine w):ℝ)*failureBound (2^prefixLength w)<1 := by
  apply lt_of_le_of_lt _ (schedule_room w large)
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast affine_count w)
  exact mul_nonneg (by positivity) (pow_nonneg failure_base_nonnegative _)

#print axioms schedule_room
#print axioms affine_room

end Paper7.NormalBarrier.WitnessPoisson
end
