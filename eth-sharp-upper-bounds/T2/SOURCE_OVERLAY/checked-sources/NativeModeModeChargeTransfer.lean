import NativeModeDenseRun
import T2LeftNeutralPadSize

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsActive
open SharpETH.Compact.NeutralPadding

/-- Transport the resources of the actual fixed scalar evaluator to any
verified common payload-volume polynomial, without choosing a per-input
machine. Both the local grouped tests and the real graph fee are paid. -/
theorem ModeCostConstants.uniform_charge (c : ModeCostConstants) (B e : Nat)
    (k : Nat) :
    ∃ A d : Nat, 1≤A ∧
    ∀ (u : RetainedPrecisionInput) (X L : Nat) (s D F : ℝ),
      u.source.length+1 ≤ B*X^e →
      ((max (L*k) 1+1:Nat):ℝ) ≤ D*s →
      CircuitBlocks.fee u.run.padded.graph.E (History.maximum u.run.padded.graph) ≤ F*s →
      c.time u k L ≤ (A:ℝ)*(X:ℝ)^d*(2:ℝ)^(((c.K:ℝ)*F+D)*s) ∧
      c.radius u ≤ A*X^d := by
  obtain ⟨H,z,pol⟩ := retained_scalar_cost_envelope c.A c.e c.K c.B c.b c.C c.f c.Q c.r
  refine ⟨H*B^z+1,e*z,by omega,?_⟩
  intro u X L s D F hsize hl hf
  obtain ⟨ht,hw⟩ := pol u k L (F*s) hf
  let R := H*(u.source.length+1)^z
  let A := H*B^z+1
  have volume : R≤A*X^(e*z) := by
    calc
      _ ≤ H*(B*X^e)^z := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
      _ = (H*B^z)*X^(e*z) := by rw [Nat.mul_pow,pow_mul,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have volR : (R:ℝ)≤(A:ℝ)*(X:ℝ)^(e*z) := by exact_mod_cast volume
  let t := max (L*k) 1
  have plus : 2^t+1≤2^(t+1) := by
    rw [pow_succ]
    have h : 1≤2^t := Nat.one_le_pow t 2 (by decide)
    omega
  have plusR : ((2^t+1:Nat):ℝ)≤(2:ℝ)^((t+1:Nat):ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast plus
  have hEnum : ((2^t+1:Nat):ℝ)≤(2:ℝ)^(D*s) := plusR.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hl)
  constructor
  · change c.time u k L ≤ (A:ℝ)*(X:ℝ)^(e*z)*(2:ℝ)^(((c.K:ℝ)*F+D)*s)
    have start : c.time u k L≤(R:ℝ)*((2^t+1:Nat):ℝ)*(2:ℝ)^((c.K:ℝ)*(F*s)) := by
      simpa only [ModeCostConstants.time,ModeCostConstants.p,ModeCostConstants.u,
        ModeCostConstants.g,ModeCostConstants.h,History.manuscriptSize] using ht
    calc
      _ ≤ ((A:ℝ)*(X:ℝ)^(e*z)*(2:ℝ)^(D*s))*(2:ℝ)^((c.K:ℝ)*(F*s)) :=
        start.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul volR hEnum (Nat.cast_nonneg _) (by positivity)) (by positivity))
      _ = _ := by
        rw [mul_assoc,←Real.rpow_add (by norm_num : 0<(2:ℝ))]
        congr 2
        ring
  · have start : c.radius u ≤ R := by
      simpa only [ModeCostConstants.radius,ModeCostConstants.p,ModeCostConstants.u,
        ModeCostConstants.g,ModeCostConstants.h,History.manuscriptSize] using hw
    exact start.trans volume

/-- A real uniform budget can be supplied to the discrete execution
record by an actual numerical ceil. Only one polynomial factor changes,
and the same real exponent is retained. -/
theorem rounded_uniform_charge (R : Nat) (hr : 0<R) {s E : ℝ}
    (hs : 0≤s) (he : 0≤E) :
    ((Nat.ceil ((R:ℝ)*(2:ℝ)^(E*s)) : Nat):ℝ) ≤
      (2*R:ℝ)*(2:ℝ)^(E*s) := by
  have one : (1:ℝ)≤(2:ℝ)^(E*s) := Real.one_le_rpow (by norm_num) (mul_nonneg he hs)
  have major : (1:ℝ) ≤ (R:ℝ)*(2:ℝ)^(E*s) :=
    one.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_le_of_lt hr))
  have h := Nat.ceil_lt_add_one (show 0≤(R:ℝ)*(2:ℝ)^(E*s) by positivity)
  nlinarith only [h.le,major]

#print axioms ModeCostConstants.uniform_charge
#print axioms rounded_uniform_charge
end SharpETH.Compact.ModeTraversal
