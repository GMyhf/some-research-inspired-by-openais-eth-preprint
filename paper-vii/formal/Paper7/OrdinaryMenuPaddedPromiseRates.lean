import Paper7.OrdinaryMenuPaddedOwnedRates
import Paper7.MainSparseOptimization

/-! Absorb the actual middle-layer promise factor into the same exponential
rate. Both the binary ceiling used for cancellation and the original
integer floor defining the source margin are retained. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open Filter
open scoped Topology

theorem cancel_binary_factor {M h C : ℕ}
    (room : Nat.clog 2 h≤M) (lower : 2^M≤h*C) :
    2^(M-Nat.clog 2 h)≤C := by
  have bound : 2^(Nat.clog 2 h)*2^(M-Nat.clog 2 h)≤2^(Nat.clog 2 h)*C := by
    calc
      _ = 2^M := by rw [←pow_add,Nat.add_sub_of_le room]
      _ ≤ h*C := lower
      _ ≤ _ := Nat.mul_le_mul_right C (Nat.le_pow_clog (by decide) h)
  exact Nat.le_of_mul_le_mul_left bound (by positivity)

theorem promise_margin_room : ∀ᶠ N : ℕ in atTop,
    2*Nat.clog 2 (N/6+1)≤logarithmicMargin N := by
  filter_upwards [MainSparse.clog_power_eventually (2*30720000*153600) 2,
    eventually_ge_atTop 2] with N size large
  let L:=Nat.clog 2 N
  let D:=30720000*(153600*L).sqrt
  have lp : 0<L := Nat.clog_pos (by decide) large
  have positive : 0<D := Nat.mul_pos (by decide)
    (Nat.sqrt_pos.mpr (Nat.mul_pos (by decide) lp))
  have cap : D≤30720000*153600*L := by
    exact (Nat.mul_le_mul_left 30720000 (Nat.sqrt_le_self (153600*L))).trans_eq (by ring)
  have capacity : (2*L)*D≤N := by
    calc
      _ ≤ (2*L)*(30720000*153600*L) := Nat.mul_le_mul_left _ cap
      _ = (2*30720000*153600)*L^2 := by ring
      _ ≤ N := size
  have floor : 2*L≤N/D := (Nat.le_div_iff_mul_le positive).mpr capacity
  have exact_floor : N/D=logarithmicMargin N := by
    unfold logarithmicMargin uniformMargin
    change N/(30720000*(153600*L).sqrt)=N/(30720000*(3840*(40*L)).sqrt)
    rw [show 3840*(40*L)=153600*L by ring]
  rw [exact_floor] at floor
  have log_le : Nat.clog 2 (N/6+1)≤L :=
    Nat.clog_mono_right 2 (by omega : N/6+1≤N)
  exact (Nat.mul_le_mul_left 2 log_le).trans floor

theorem promise_exponential_rate : ∀ᶠ N : ℕ in atTop,∀ C : ℕ,
    2^logarithmicMargin N≤(N/6+1)*C →
      (2:ℝ)^((N:ℝ)/(192675840000*Real.sqrt (Real.logb 2 N)))≤C := by
  filter_upwards [logarithmic_exponent,promise_margin_room,eventually_ge_atTop 2]
    with N scale room large
  intro C lower
  let E:=logarithmicMargin N-Nat.clog 2 (N/6+1)
  have cost : 2^E≤C := cancel_binary_factor (by omega) lower
  have half : (logarithmicMargin N:ℝ)≤2*(E:ℝ) := by
    have h : logarithmicMargin N≤2*E := by dsimp [E];omega
    exact_mod_cast h
  have scale_ : (N:ℝ)≤48168960000*(logarithmicMargin N:ℝ)*
      ((Nat.clog 2 N).sqrt:ℝ) := by exact_mod_cast scale
  have grow := mul_le_mul_of_nonneg_left (binary_log_root large)
    (show (0:ℝ)≤48168960000*(logarithmicMargin N:ℝ) by positivity)
  have grow_margin := mul_le_mul_of_nonneg_left half
    (show (0:ℝ)≤96337920000*Real.sqrt (Real.logb 2 (N:ℝ)) by positivity)
  have log_positive : 0<Real.logb 2 (N:ℝ) :=
    Real.logb_pos (by norm_num : (1:ℝ)<2)
      (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega))
  have denominator : 0<192675840000*Real.sqrt (Real.logb 2 (N:ℝ)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr log_positive)
  have exponent : (N:ℝ)/(192675840000*Real.sqrt (Real.logb 2 (N:ℝ)))≤(E:ℝ) := by
    apply (div_le_iff₀ denominator).mpr
    nlinarith only [scale_,grow,grow_margin]
  have powers := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) exponent
  rw [Real.rpow_natCast] at powers
  exact powers.trans (by exact_mod_cast cost)

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.cancel_binary_factor
#print axioms Paper7.OrdinaryMenuCore.Padded.promise_margin_room
#print axioms Paper7.OrdinaryMenuCore.Padded.promise_exponential_rate
