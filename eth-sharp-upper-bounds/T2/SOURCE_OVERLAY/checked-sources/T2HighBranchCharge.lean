import T2HighBranchExponent
import SharpFlowerOuterRate

set_option autoImplicit false
noncomputable section
namespace SharpETH.Ordinary

/-- Pay every high branch, at the source ceiling-root threshold, without
inflating the target exponent or charging elapsed time as workspace.
This certificate covers the measured loop core; input/output costs are
separate additions to its polynomial factors. -/
theorem high_branch_sharp_overhead {n h P T : Nat} {c : ℝ} {A : Nat}
    (hn : 20 ≤ n) (hh : h ≤ n / highRoot (Nat.clog 2 n))
    (hc : 0 ≤ c) (hT : (T:ℝ) ≤ (A:ℝ)*(2:ℝ)^(c*generalScale n)) :
    ((P+2^h*(P+28*T) : Nat) : ℝ) ≤
      (2*(P:ℝ)+28*A)*(2:ℝ)^((c+1)*generalScale n) := by
  open ETHSharpOuter.SparseDfs.Flower.CanonicalIngress in
  have hZ : 0 ≤ generalScale n := generalScale_nonneg hn
  open ETHSharpOuter.SparseDfs.Flower.CanonicalIngress in
  have ht : (h:ℝ) ≤ generalScale n :=
    (Nat.cast_le.mpr hh).trans ((high_branch_exponent (by omega)).trans (walkScale_le_general hn))
  have hb : (2:ℝ)^(h:ℝ) ≤ (2:ℝ)^generalScale n :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
  have one : 1 ≤ (2:ℝ)^(c*generalScale n) := Real.one_le_rpow (by norm_num) (mul_nonneg hc hZ)
  have one' : 1 ≤ (2:ℝ)^((c+1)*generalScale n) := Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) hZ)
  push_cast
  rw [← Real.rpow_natCast (2:ℝ) h]
  have pref : (P:ℝ)+28*(T:ℝ) ≤ ((P:ℝ)+28*A)*(2:ℝ)^(c*generalScale n) := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) one)
      (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 28)))
  calc
    (P:ℝ)+(2:ℝ)^(h:ℝ)*((P:ℝ)+28*T) ≤
      (P:ℝ)*(2:ℝ)^((c+1)*generalScale n) +
      (2:ℝ)^generalScale n*(((P:ℝ)+28*A)*(2:ℝ)^(c*generalScale n)) :=
        add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) one') (mul_le_mul hb pref (by positivity) (by positivity))
    _ = _ := by
      have hh' : (2:ℝ)^generalScale n*(2:ℝ)^(c*generalScale n) =
          (2:ℝ)^((c+1)*generalScale n) := by
        rw [← Real.rpow_add (by norm_num)]
        ring_nf
      calc
        _ = (P:ℝ)*(2:ℝ)^((c+1)*generalScale n) +
          ((P:ℝ)+28*A)*((2:ℝ)^generalScale n*(2:ℝ)^(c*generalScale n)) := by ring
        _ = _ := by rw [hh']; ring

#print axioms high_branch_sharp_overhead
end SharpETH.Ordinary

