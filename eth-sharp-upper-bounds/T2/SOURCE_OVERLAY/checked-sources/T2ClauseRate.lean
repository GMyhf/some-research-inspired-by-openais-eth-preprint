import T2ClauseCap
import GeneralSharpScale

set_option autoImplicit false
noncomputable section
namespace SharpETH.Ordinary
open SharpETH.Fixed.CanonicalDispatch

/-- Numerical rate of the selected clause-network branch on (n≥20).
The sharp fixed-density guarantee uses a different bound on the same
verified T1 program; it is not inferred from this weaker estimate. -/
theorem clause_cap_general_exponent (k K : Nat) (i : SharpETH.Fixed.CanonicalDispatch.Input) (hn : 20 ≤ i.n) :
    exponent k K i (clauseCap i) ≤
      ((K : ℝ)*Real.sqrt (1+Real.logb 2 (8*max 1 (k : ℝ)))*(64*(k : ℝ)+11)) *
        generalScale i.n := by
  let n := i.n
  let x := (n : ℝ)
  let L := Real.logb 2 x
  let V := Real.logb 2 L
  let A := (K : ℝ)*Real.sqrt (1+Real.logb 2 (8*max 1 (k : ℝ)))
  have hx : (20:ℝ) ≤ x := by dsimp only [x,n]; exact_mod_cast hn
  have hL : 2 ≤ L := by
    calc
      2 = Real.logb 2 4 := by
        rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
        norm_num
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hV : 1 ≤ V := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL
  have νB : (officialDensity n : ℝ) ≤ 2*V := SharpETH.officialDensity_compare hn |>.2
  have h : 8*(4*(k:ℝ)*(officialDensity n : ℝ)+1)+3 ≤ (64*(k:ℝ)+11)*V := by
    nlinarith [mul_le_mul_of_nonneg_left νB (show (0:ℝ) ≤ (k:ℝ) by positivity)]
  have hs : x/Real.sqrt (Real.logb 2 (x+16)) ≤ x/Real.sqrt L := by
    apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by linarith))
    exact Real.sqrt_le_sqrt (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith))
  have A0 : 0 ≤ A := by dsimp [A]; positivity
  have hnon : 0 ≤ (64*(k:ℝ)+11)*V := by positivity
  rw [clauseCap,if_neg (not_lt_of_ge hn)]
  unfold exponent
  change (K:ℝ)*(8*(4*(k:ℝ)*(officialDensity n : ℝ)+1)+3)*Real.sqrt (1+Real.logb 2 (8*max 1 (k:ℝ)))*
      (x/Real.sqrt (Real.logb 2 (x+16))) ≤ _
  calc
    _ = A*(8*(4*(k:ℝ)*(officialDensity n : ℝ)+1)+3)*(x/Real.sqrt (Real.logb 2 (x+16))) := by dsimp [A]; ring
    _ ≤ (A*((64*(k:ℝ)+11)*V))*(x/Real.sqrt L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h A0) hs (by positivity) (mul_nonneg A0 hnon)
    _ = _ := by unfold generalScale; dsimp [A,n,x,L,V]; ring

#print axioms clause_cap_general_exponent
end SharpETH.Ordinary



