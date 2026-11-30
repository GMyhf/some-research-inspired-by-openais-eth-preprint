import Paper7.NormalBarrierSparseWalshCICondenserParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The integer condenser estimates give the exact real exponent for
every fixed positive alpha. The polynomial in the dimension may depend
on alpha and the fixed accuracy of the expander. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser.Parameters

theorem choose_exponent (α : ℝ) (pos : 0<α) :
    ∃t:ℕ,0<t ∧ (1:ℝ)/t≤α := by
  obtain ⟨t,ht⟩:=exists_nat_gt (1/α)
  have tp:(0:ℝ)<t:=lt_trans (by positivity) ht
  refine ⟨t,by exact_mod_cast tp,?_⟩
  exact (div_le_iff₀ tp).mpr (by linarith [(div_lt_iff₀ pos).mp ht])

theorem bin_rate (α : ℝ) (t c w s : ℕ) (tp : 0<t) (trade : (1:ℝ)/t≤α)
    (spos : 0<s) (scap : s≤2^w) :
    (bins t c w s:ℝ)≤(q t c w:ℝ)*(8*(s:ℝ))^(1+α) := by
  have power : (bins t c w s:ℝ)^t≤(q t c w:ℝ)^t*(8*(s:ℝ))^(t+1) := by exact_mod_cast bins_root t c w s spos scap
  have st : (0:ℝ)<t := by exact_mod_cast tp
  have ss : 1≤8*(s:ℝ) := by have : (1:ℝ)≤s := by exact_mod_cast spos
                            linarith
  have identity : ((8*(s:ℝ))^(1+1/(t:ℝ)))^t=(8*(s:ℝ))^(t+1) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),←Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  calc
    _≤(q t c w:ℝ)*(8*(s:ℝ))^(1+1/(t:ℝ)) := by
      have dominates : (bins t c w s:ℝ)^t≤((q t c w:ℝ)*(8*(s:ℝ))^(1+1/(t:ℝ)))^t := by
        rwa [mul_pow,identity]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) tp.ne').mp dominates
    _≤_ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ss (by linarith)) (by positivity)

theorem near_linear (α : ℝ) (pos : 0<α) (c : ℕ) :
    ∃t:ℕ,0<t ∧ ∀w s:ℕ,0<s → s≤2^w →
      (bins t c w s*q t c w^2:ℝ)≤
        (8:ℝ)^(1+α)*(s:ℝ)^(1+α)*(2*(budget c w:ℝ))^(6*(t+1)) := by
  obtain ⟨t,tp,trade⟩:=choose_exponent α pos
  refine ⟨t,tp,?_⟩
  intro w s sp sc
  have rows:=bin_rate α t c w s tp trade sp sc
  have seeds : (q t c w:ℝ)≤(2*(budget c w:ℝ))^(2*(t+1)) := by exact_mod_cast seed_bound t c w
  have ub : (q t c w:ℝ)^3≤(2*(budget c w:ℝ))^(6*(t+1)) := by
    have := pow_le_pow_left₀ (by positivity) seeds 3
    rwa [←pow_mul,show 2*(t+1)*3=6*(t+1) by ring] at this
  rw [Real.mul_rpow (by norm_num) (by positivity)] at rows
  calc
    _≤((q t c w:ℝ)*((8:ℝ)^(1+α)*(s:ℝ)^(1+α)))*(q t c w:ℝ)^2 := mul_le_mul_of_nonneg_right rows (by positivity)
    _=(8:ℝ)^(1+α)*(s:ℝ)^(1+α)*(q t c w:ℝ)^3 := by ring
    _≤_ := mul_le_mul_of_nonneg_left ub (by positivity)

end Paper7.NormalBarrier.SparseWalshCI.Condenser.Parameters
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.Parameters.near_linear
