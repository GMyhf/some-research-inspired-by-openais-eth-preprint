import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace SharpETH.Ordinary

/-- Add the physically measured dispatcher and optional trim to a run.
Neither the number of steps nor a clock certificate is used as space. -/
theorem t2_finish_charge (H h G g B b F f V v L q t u W : Nat)
    (hlen : q ≤ L) (hL : 1 ≤ L) (E : ℝ) (hE : 0 ≤ E)
    (hstep : u ≤ H*L^h+1+G*L^g+B*(L+q)^b+t)
    (ht : (t:ℝ) ≤ (F:ℝ)*(L:ℝ)^f*(2:ℝ)^E)
    (hW : W ≤ V*L^v) :
    (u:ℝ) ≤ ((H+1+G+B*2^b+F:Nat):ℝ)*(L:ℝ)^(max h (max g (max b f)))*(2:ℝ)^E ∧
    max (H*L^h) (G*L^g+(B*(L+q)^b+W)) ≤ (H+G+B*2^b+V)*L^(max h (max g (max b v))) := by
  let J := max h (max g (max b f))
  let U := max h (max g (max b v))
  have mul_mono (a p j : Nat) (hp : p ≤ j) : a*L^p ≤ a*L^j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL hp)
  have trim : B*(L+q)^b ≤ (B*2^b)*L^b := by
    calc
      _ ≤ B*(2*L)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b)
      _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc]
  have time_over : H*L^h+1+G*L^g+B*(L+q)^b ≤ (H+1+G+B*2^b)*L^J := by
    have a := mul_mono H h J (by dsimp [J]; omega)
    have c := mul_mono G g J (by dsimp [J]; omega)
    have bnd := trim.trans (mul_mono (B*2^b) b J (by dsimp [J]; omega))
    have one : 1 ≤ L^J := Nat.one_le_pow _ _ hL
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have space_over : H*L^h+G*L^g+B*(L+q)^b+W ≤ (H+G+B*2^b+V)*L^U := by
    have a := mul_mono H h U (by dsimp [U]; omega)
    have c := mul_mono G g U (by dsimp [U]; omega)
    have bnd := trim.trans (mul_mono (B*2^b) b U (by dsimp [U]; omega))
    have w := hW.trans (mul_mono V v U (by dsimp [U]; omega))
    simp only [Nat.add_mul]
    omega
  have oneE : 1 ≤ (2:ℝ)^E := Real.one_le_rpow (by norm_num) hE
  have hfN := mul_mono F f J (by dsimp [J]; omega)
  have hfR : (F:ℝ)*(L:ℝ)^f ≤ (F:ℝ)*(L:ℝ)^J := by exact_mod_cast hfN
  have ho : u ≤ (H+1+G+B*2^b)*L^J+t := hstep.trans (Nat.add_le_add_right time_over _)
  have hr : (u:ℝ) ≤ (((H+1+G+B*2^b)*L^J:Nat):ℝ)+(t:ℝ) := by exact_mod_cast ho
  constructor
  · calc
      _ ≤ (((H+1+G+B*2^b)*L^J:Nat):ℝ)+(t:ℝ) := hr
      _ ≤ (((H+1+G+B*2^b)*L^J:Nat):ℝ)*(2:ℝ)^E +
        ((F:ℝ)*(L:ℝ)^J)*(2:ℝ)^E := add_le_add
          (le_mul_of_one_le_right (Nat.cast_nonneg _) oneE)
          (ht.trans (mul_le_mul_of_nonneg_right hfR (by positivity)))
      _ = _ := by push_cast; ring
  · exact (show _ ≤ H*L^h+G*L^g+B*(L+q)^b+W by omega).trans space_over

#print axioms t2_finish_charge
end SharpETH.Ordinary

