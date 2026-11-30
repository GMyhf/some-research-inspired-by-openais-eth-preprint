import GeneralSharpScale
import LogAbsorption

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact
open Filter
open scoped Topology

private theorem root_scale {n : Nat} (hn : 20≤n) :
    (n:ℝ)/Real.sqrt (Real.logb 2 (n:ℝ)) ≤ generalScale n := by
  let L := Real.logb 2 (n:ℝ)
  have hnR : (20:ℝ)≤n := by exact_mod_cast hn
  have hL : 2≤L := by
    calc
      2 = Real.logb 2 4 := by
        rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
        norm_num
      _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hlog : 1≤Real.logb 2 L := by
    calc
      1=Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _≤_ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL
  unfold generalScale
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hlog) (Real.sqrt_nonneg _)

theorem eventually_base_bound_general :
    ∀ᶠ n : Nat in atTop,
      1≤generalScale n ∧
        (n:ℝ)/Real.sqrt (Real.logb 2 (n:ℝ))≤generalScale n := by
  have h := tendsto_natCast_atTop_atTop.eventually (eventually_log_power_le_sharp_scale 0)
  filter_upwards [h,eventually_ge_atTop (20:Nat)] with n a hn
  have h' : (1:ℝ) ≤ (n:ℝ)/Real.sqrt (Real.logb 2 (n:ℝ)) := by
    simpa only [pow_zero] using a
  exact ⟨h'.trans (root_scale hn),root_scale hn⟩

/-- Square-root-sharp local enumeration dominates the entire counted
coefficient expansion, including the fixed extra work from neutral pads.
This only absorbs the numerical exponent, not any actual tape call. -/
theorem eventually_local_enumeration_scale (B k c : Nat) :
    ∀ᶠ n : Nat in atTop, ∀ L : Nat, L≤B*(Nat.clog 2 n)^c →
      ((max (L*k) 1+1:Nat):ℝ) ≤ ((B:ℝ)*k*2^c+2)*generalScale n := by
  have h := tendsto_natCast_atTop_atTop.eventually (eventually_log_power_le_sharp_scale c)
  filter_upwards [h,eventually_ge_atTop (20:Nat),eventually_base_bound_general] with n small hn scale
  intro L hL
  let l := Real.logb 2 (n:ℝ)
  let b := Nat.clog 2 n
  have hnR : (20:ℝ)≤n := by exact_mod_cast hn
  have l1 : 1≤l := by
    calc
      1=Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _≤l := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have b_le : (b:ℝ)≤2*l := by
    have eq : b=Nat.ceil l := by
      simpa only [b,l,Nat.cast_ofNat] using (Real.natCeil_logb_natCast 2 n).symm
    rw [eq]
    have h := Nat.ceil_lt_add_one (show 0≤l by linarith)
    linarith
  have castBound : ((L*k:Nat):ℝ) ≤ ((B:ℝ)*k)*(b:ℝ)^c := by
    have h' := Nat.mul_le_mul_right k hL
    exact_mod_cast (show L*k ≤ B*k*b^c from by
      change L*k ≤ B*k*(Nat.clog 2 n)^c
      simpa only [Nat.mul_right_comm] using h')
  have powBound : (b:ℝ)^c ≤ 2^c*l^c := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) b_le _
  have lk : ((L*k:Nat):ℝ)≤((B:ℝ)*k*2^c)*generalScale n := by
    calc

      _ ≤ ((B:ℝ)*k)*(b:ℝ)^c := castBound
      _ ≤ ((B:ℝ)*k)*((2:ℝ)^c*l^c) := mul_le_mul_of_nonneg_left powBound (by positivity)
      _ = ((B:ℝ)*k*2^c)*l^c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (small.trans scale.2) (by positivity)
  have max_bound : max (L*k) 1+1≤L*k+2 := by omega
  have two : (2:ℝ)≤2*generalScale n := by linarith [scale.1]
  calc
    _ ≤ ((L*k+2:Nat):ℝ) := by exact_mod_cast max_bound

    _ ≤ _ := by
      rw [add_mul]
      simpa only [Nat.cast_add,Nat.cast_ofNat] using add_le_add lk two

#print axioms eventually_base_bound_general
#print axioms eventually_local_enumeration_scale
end SharpETH.Compact
