import Paper7.NativeGraphActiveDegrees
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The integer criterion for the D1 degree bound is exactly the
printed upward rounding of the real edge-to-degree ratio. -/
set_option exponentiation.threshold 1010
namespace Paper7.NativePhysicalSlots.Packing
open Real

theorem printed_round (s δ:ℕ) (pos:0<δ):
    ratioRound s δ=⌈2*((s:ℝ)/δ)^((1000:ℝ)⁻¹)⌉₊:=by
  let x:ℝ:=(s:ℝ)/δ
  have xp:0≤x:=by dsimp [x];positivity
  have dp:0<(δ:ℝ):=by exact_mod_cast pos
  have criterion (m:ℕ):⌈2*x^((1000:ℝ)⁻¹)⌉₊≤m ↔ 2^1000*s≤m^1000*δ:=by
    rw [Nat.ceil_le,←pow_le_pow_iff_left₀ (n:=1000) (by positivity : (0:ℝ)≤2*x^((1000:ℝ)⁻¹)) (Nat.cast_nonneg m) (by decide)]
    rw [mul_pow,show (x^((1000:ℝ)⁻¹))^1000=x from Real.rpow_inv_natCast_pow xp (by decide : 1000≠0)]
    dsimp only [x]
    rw [←mul_div_assoc,div_le_iff₀ dp]
    exact_mod_cast Iff.rfl
  apply Nat.le_antisymm
  · exact (rounded_ratio s δ _ pos).mpr ((criterion _).mp le_rfl)
  · exact (criterion _).mpr ((rounded_ratio s δ _ pos).mp le_rfl)

end Paper7.NativePhysicalSlots.Packing
#print axioms Paper7.NativePhysicalSlots.Packing.printed_round
