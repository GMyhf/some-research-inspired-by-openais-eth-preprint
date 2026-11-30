import Paper7.CircuitEncodingLength
import Paper7.ReductionPolynomialOverhead

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
open Asymptotics Filter

def ceilingInputs (s : ℕ):=8*(s+2)/CircuitEncoding.Code.scale s
def timing (K d f s : ℕ):=K*(s+1)^d*2^(f*ceilingInputs s)

theorem slope (k s : ℕ) (large:2^(24*k)≤s):k*ceilingInputs s≤s:=by
  have positive:0<s:=lt_of_lt_of_le (Nat.two_pow_pos _) large
  have logs:24*k≤(s+2).log2:=(Nat.le_log2 (by omega)).mpr (by omega)
  have cap:ceilingInputs s*CircuitEncoding.Code.scale s≤8*(s+2):=Nat.div_mul_le_self _ _
  have div_:24*k≤CircuitEncoding.Code.scale s:=by unfold CircuitEncoding.Code.scale;omega
  have budget:ceilingInputs s*(24*k)≤8*(s+2):=(Nat.mul_le_mul_left _ div_).trans cap
  nlinarith only [budget,positive]

theorem little:(fun s=>(ceilingInputs s:ℝ))=o[atTop](fun s : ℕ=>(s:ℝ)):=by
  apply IsLittleO.of_bound
  intro ε pos
  obtain ⟨k,h⟩:=exists_nat_ge ((1:ℝ)/ε)
  have one:1≤ε*(k:ℝ):=by simpa only [mul_comm] using (div_le_iff₀ pos).mp h
  filter_upwards [eventually_ge_atTop (2^(24*k))] with s large
  simp only [Real.norm_natCast]
  have small:(k:ℝ)*(ceilingInputs s:ℝ)≤(s:ℝ):=by exact_mod_cast slope k s large
  calc
    (ceilingInputs s:ℝ) ≤ (ε*(k:ℝ))*(ceilingInputs s:ℝ):=by simpa only [one_mul] using mul_le_mul_of_nonneg_right one (Nat.cast_nonneg (ceilingInputs s))
    _=ε*((k:ℝ)*(ceilingInputs s:ℝ)):=mul_assoc .. 
    _≤ε*s:=mul_le_mul_of_nonneg_left small pos.le

theorem original_rate (K d f : ℕ):ReductionCalls.Subexponential (timing K d f):=by
  apply ReductionCalls.polynomial_exponential (little.const_mul_left (f:ℝ)) (max 1 (K:ℝ)) d (le_max_left ..)
  · exact Eventually.of_forall (fun _=>mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · apply Eventually.of_forall
    intro s
    change (timing K d f s:ℝ)≤max 1 (K:ℝ)*((s:ℝ)+1)^d*(2:ℝ)^((f:ℝ)*(ceilingInputs s:ℝ))
    unfold timing
    push_cast
    rw [←Nat.cast_mul,Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity)

end Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.original_rate

