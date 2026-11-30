import SharpFlowerOuterRate
import ModeVisitSharpRate

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Filter
open scoped Topology
open SharpETH (generalScale)
open CanonicalIngress (walkScale_le_general)

private theorem one_le_general (n : Nat) (h : 20≤n) : (1:ℝ)≤generalScale n := by
  let x : ℝ := n
  have hx2 : (2:ℝ)≤x := by
    change (2:ℝ)≤(n:ℝ)
    exact_mod_cast (show 2≤n by omega)
  have hp : 0<x := by linarith
  have hpow (t : Nat) : t≤2^t := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ]
      have p:=Nat.two_pow_pos t
      omega
  have hlog : Real.logb 2 x≤x := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hp).2
    change (n:ℝ)≤(2:ℝ)^(n:ℝ)
    rw [Real.rpow_natCast]
    exact_mod_cast hpow n
  have lpos : 0<Real.logb 2 x := Real.logb_pos (by norm_num) (by linarith)
  have a : Real.sqrt (Real.logb 2 x)≤x :=
    (Real.sqrt_le_iff.mpr ⟨hp.le,hlog.trans (by nlinarith)⟩)
  have t : (1:ℝ)≤x/Real.sqrt (Real.logb 2 x) := by
    exact (le_div_iff₀ (Real.sqrt_pos.2 lpos)).2 (by simpa using a)
  exact t.trans (walkScale_le_general h)

/-- Explicit finite-prefix completion of the standard eventual log-power
absorption. The coefficient is chosen once and applies to every n≥20. -/
theorem uniform_log_power_to_general (e : Nat) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : Nat, 20≤n →
      ((Nat.clog 2 n+1:Nat):ℝ)^e≤C*generalScale n := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (SharpETH.eventually_log_power_le_sharp_scale e)
  let U : Nat := max 20 (Nat.ceil R)
  let B : ℝ := ((Nat.clog 2 U+1:Nat):ℝ)^e
  let C : ℝ := max (3^e) B
  have Cpos : 0≤C := (by positivity : 0≤(3:ℝ)^e).trans (le_max_left _ _)
  refine ⟨C,Cpos,?_⟩
  intro n hn
  have g1 := one_le_general n hn
  by_cases large : U≤n
  · let x : ℝ := n
    have hx2 : (2:ℝ)≤x := by
      change (2:ℝ)≤(n:ℝ)
      exact_mod_cast (show 2≤n by omega)
    have L1 : (1:ℝ)≤Real.logb 2 x := by
      rw [←Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx2
    have hz : ((n-1 : Nat):ℝ)+1≤x^1 := by
      change ((n-1 : Nat):ℝ)+1≤(n:ℝ)^1
      rw [pow_one]
      exact_mod_cast ((Nat.sub_add_cancel (show 1≤n by omega)).le)
    have hh := SharpETH.ModeBudget.radix_clog_le x 1 (n-1) hx2 hz
    rw [Nat.sub_add_cancel (show 1≤n by omega)] at hh
    have width : ((Nat.clog 2 n+1:Nat):ℝ)≤3*Real.logb 2 x := by
      push_cast
      norm_num at hh
      linarith
    have largeR : R≤x := (Nat.le_ceil R).trans (by
      change ((Nat.ceil R:Nat):ℝ)≤(n:ℝ)
      exact_mod_cast (le_trans (le_max_right 20 _) large))
    have tail : (Real.logb 2 x)^e≤generalScale n := (hR x largeR).trans
      (walkScale_le_general hn)
    calc
      _ ≤ (3*Real.logb 2 x)^e := pow_le_pow_left₀ (by positivity) width _
      _ ≤ 3^e*generalScale n := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left tail (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · have l : n≤U := by omega
    have m : Nat.clog 2 n+1≤Nat.clog 2 U+1 := Nat.add_le_add_right (Nat.clog_mono_right 2 l) _
    have p : ((Nat.clog 2 n+1:Nat):ℝ)^e≤B := by
      dsimp only [B]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast m) _
    exact p.trans ((le_max_right _ _).trans (le_mul_of_one_le_right Cpos g1))

/-- Absorb an integer exponential trial cap while keeping the size parameter
and the finite exception threshold of the real T2 endpoint. -/
theorem literal_trial_scale (A e : Nat) :
    ∃ C : ℝ, 0≤C ∧ ∀ n r : Nat, 20≤n →
      r≤2^(A*(Nat.clog 2 n+1)^e) →
      (r:ℝ)≤(2:ℝ)^(C*generalScale n) := by
  obtain ⟨C,hC,absorb⟩ := uniform_log_power_to_general e
  refine ⟨(A:ℝ)*C,mul_nonneg (by positivity) hC,?_⟩
  intro n r hn cap
  have h : (r:ℝ)≤(2:ℝ)^(A*(Nat.clog 2 n+1)^e) := by exact_mod_cast cap
  apply h.trans
  rw [←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Nat.cast_add,Nat.cast_one] using absorb n hn) (by positivity)

#print axioms uniform_log_power_to_general
#print axioms literal_trial_scale
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer