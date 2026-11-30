import GeneralSharpScale
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false
noncomputable section
namespace SharpETH.Ordinary

/-- Exact ceiling square root, including perfect squares and zero.
This is not floor(sqrt lmb)+1 on square lmb. -/
def highRoot (lmb : Nat) : Nat := if lmb=0 then 0 else Nat.sqrt (lmb-1)+1

theorem highRoot_square (lmb : Nat) : lmb ≤ highRoot lmb ^ 2 := by
  by_cases h : lmb=0
  · simp [h,highRoot]
  · have e : lmb-1 < (Nat.sqrt (lmb-1)+1)^2 :=
      Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
    simp only [highRoot,if_neg h]
    omega

theorem highRoot_least (lmb q : Nat) (h : lmb ≤ q^2) : highRoot lmb ≤ q := by
  by_cases hz : lmb=0
  · simp [highRoot,hz]
  · have hh : lmb-1 < q^2 := by omega
    have hlt := Nat.sqrt_lt'.mpr hh
    simp only [highRoot,if_neg hz]
    omega

/-- The integer number of high-mode calls is never charged with an extra
loglog in its exponent, including at square clogs. -/
theorem high_branch_exponent {n : Nat} (hn : 2 ≤ n) :
    ((n / highRoot (Nat.clog 2 n) : Nat) : ℝ) ≤
      (n:ℝ)/Real.sqrt (Real.logb 2 (n:ℝ)) := by
  let lmb := Nat.clog 2 n
  let q := highRoot lmb
  let L := Real.logb 2 (n:ℝ)
  have hlam : 0 < lmb := Nat.clog_pos (by decide) hn
  have qp : 0 < q := by simp [q,highRoot,ne_of_gt hlam]
  have hqr : 0 < (q:ℝ) := by exact_mod_cast qp
  have hn' : (1:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) hn)
  have hLp : 0 < L := Real.logb_pos (by norm_num) hn'
  have eq : (lmb:ℝ) = (Nat.ceil L:ℝ) := by
    exact congrArg (fun k : Nat => (k:ℝ))
      (by simpa only [Nat.cast_ofNat] using (Real.natCeil_logb_natCast 2 n).symm :
        lmb = Nat.ceil L)
  have hlog : L ≤ (lmb:ℝ) := eq ▸ Nat.le_ceil _
  have hsq : (lmb:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast highRoot_square lmb
  have hroot : Real.sqrt L ≤ (q:ℝ) := by
    have h := Real.sqrt_le_sqrt (hlog.trans hsq)
    rwa [Real.sqrt_sq hqr.le] at h
  change ((n/q:Nat):ℝ) ≤ (n:ℝ)/Real.sqrt L
  calc
    _ ≤ (n:ℝ)/(q:ℝ) := by
      apply (le_div_iff₀ hqr).2
      exact_mod_cast Nat.div_mul_le_self n q
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hLp) hroot

#print axioms highRoot_square
#print axioms highRoot_least
#print axioms high_branch_exponent
end SharpETH.Ordinary


