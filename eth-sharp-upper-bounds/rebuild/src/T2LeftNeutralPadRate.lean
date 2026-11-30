import T2LeftNeutralPadDegree
import T2RightModeFee

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsActive.History
open NativeBucket.Width.NativeModeMetadata
open NativeBucket.Width.Menu (sAt physical_wires_at_density)
open scoped BigOperators

/-- The sharp density fee on the same physical graph run by D1. The
padding contributes at most n edges and changes the actual maximum
degree to exactly max(old,1). In particular original E need not be
positive, and the charged degree is not replaced by a larger cutoff. -/
theorem actual_padded_mode_fee_at_density (a : Padded) {n K A C c : Nat}
    (hn : 20 ≤ n) (hpad : 0<a.padding) (pad_le : a.padding≤n)
    (hJ : a.a.m.a.J*a.a.m.a.J ≤ A*n) (hK : K ≤ C*n)
    (hmode : (∑ q, a.a.m.d q) ≤ K)
    (hinc : (∑ q,(sAt a.a.m.a a.a.m.d q).b.Ngh) ≤ K*(Nat.clog 2 n)^c)
    (hgroup : ∀ s g, (a.a.m.group s g (fun _=>false)).totalWidth ≤
      Nat.ceil (((n:ℝ)*SharpETH.officialDensity n)^(9/10:ℝ))) :
    CircuitBlocks.fee a.graph.E (maximum a.graph) ≤
      (2*((A+C*(c+3)+2:Nat):ℝ)*Real.sqrt 10)*SharpETH.generalScale n := by
  let W := A+C*(c+3)+2
  let s : ℝ := (n:ℝ)*SharpETH.officialDensity n
  have hn4 : 2^(2^(1:Nat)) ≤ n := by norm_num; omega
  have hOne : 1 ≤ SharpETH.officialDensity n :=
    SharpETH.officialDensity_eventually 1 n hn4
  have hnR : (20:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 < s := by
    have hdR : (1:ℝ) ≤ SharpETH.officialDensity n := by exact_mod_cast hOne
    have h := le_mul_of_one_le_right (show (0:ℝ) ≤ n from Nat.cast_nonneg _) hdR
    dsimp only [s]
    linarith
  have e : a.a.graph.E ≤ (A+C*(c+3))*(n*SharpETH.officialDensity n) :=
    physical_wires_at_density a.a.m.a a.a.m.d (by omega) hJ hK a.a.m.legal hmode hinc
  have nle : n ≤ n*SharpETH.officialDensity n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hOne
  have wire : a.graph.E ≤ W*(n*SharpETH.officialDensity n) := by
    change a.a.graph.E+a.padding ≤ _
    calc
      _ ≤ (A+C*(c+3))*(n*SharpETH.officialDensity n)+(n*SharpETH.officialDensity n) :=
        Nat.add_le_add e (pad_le.trans nle)
      _ ≤ _ := by
        dsimp only [W]
        simp only [Nat.add_mul]
        omega
  have wireR : (a.graph.E:ℝ) ≤ W*s := by
    dsimp only [s]
    exact_mod_cast wire
  have wR : (2:ℝ) ≤ W := by exact_mod_cast (show 2 ≤ W by dsimp [W]; omega)
  have cap_old : maximum a.a.graph ≤ Nat.ceil (s^(9/10:ℝ)) :=
    actual_maximum_le_group_width a.a _ hgroup
  have ceiling : 1 ≤ Nat.ceil (s^(9/10:ℝ)) :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) _))
  have cap : maximum a.graph ≤ Nat.ceil (s^(9/10:ℝ)) := by
    rw [actual_padded_maximum a hpad]
    exact max_le cap_old ceiling
  have positive : 0 < maximum a.graph := by
    rw [actual_padded_maximum a hpad]
    exact Nat.zero_lt_one.trans_le (Nat.le_max_right _ _)
  have dR : (maximum a.graph:ℝ) ≤ 2*s^(9/10:ℝ) :=
    (show (maximum a.graph:ℝ) ≤ ((max (maximum a.graph) (Nat.ceil (s^(9/10:ℝ))):Nat):ℝ)
      from by exact_mod_cast (Nat.le_max_left (maximum a.graph) (Nat.ceil (s^(9/10:ℝ))))).trans
      (SharpETH.DenseRate.ceil_degree_envelope hs cap)
  calc
    _ ≤ ((W:ℝ)*Real.sqrt 10)*(s/Real.sqrt (Real.logb 2 s)) :=
      SharpETH.DenseRate.native_fee_envelope hs wR wireR positive dR
    _ ≤ ((W:ℝ)*Real.sqrt 10)*(2*SharpETH.generalScale n) :=
      mul_le_mul_of_nonneg_left (SharpETH.officialDense_scale hn) (by positivity)
    _ = _ := by dsimp only [W]; ring

#print axioms actual_padded_mode_fee_at_density
end SharpETH.Compact.NeutralPadding