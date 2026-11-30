import Paper7.CircuitBlocksD2RateHeights
import Paper7.NativeDfsTimeEnvelope

/-! At positive edge count the D1 scale is exactly the original M.
At M=0 the public s and degree are both one, so a fixed constant
absorbs the finite zero-edge case into the original fee. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsActive NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def gainPad (K:ℕ):ℕ:=⌈Rate.gain K 1 1⌉₊+1
theorem gainPad_pos (K:ℕ):0<gainPad K:=Nat.zero_lt_succ _
theorem gain_at_source (K:ℕ) (h:Direct.Problem) (a:ActualRoot h):
    Rate.gain K h.g.s h.g.delta≤(gainPad K:ℝ)*Rate.gain K h.g.E h.g.delta:=by
  have pad:1≤(gainPad K:ℝ):=by exact_mod_cast gainPad_pos K
  by_cases zero:h.g.E=0
  · have s:h.g.s=1:=by rw [a.scale,zero];rfl
    have hi:h.g.delta≤1:=a.limits.degreeSize.trans_eq s
    have d:h.g.delta=1:=by have:=a.limits.positive;omega
    rw [s,d,zero]
    have own:Rate.gain K 1 1≤(gainPad K:ℝ):=(Nat.le_ceil _).trans
      (Nat.cast_le.mpr (Nat.le_succ _))
    exact own.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (Rate.gain_one ..))
  · have s:h.g.s=h.g.E:=a.scale.trans (max_eq_right (by omega))
    rw [s];exact le_mul_of_one_le_left (zero_le_one.trans (Rate.gain_one ..)) pad
end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.gain_at_source

