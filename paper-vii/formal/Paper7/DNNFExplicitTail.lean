import Paper7.DNNFExplicitActions
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

/-! Frequencies outside the strict central quarter-square are paid for
by the two actual unit-translation edges. Even moduli and their half-way
representatives are included. -/
noncomputable section
namespace Paper7.DNNF.Explicit
open scoped BigOperators
open Complex ZMod
variable {N : ℕ} [NeZero N]

theorem representative_abs (a : ZMod N) : 2*|a.valMinAbs|≤(N:ℤ) := by
  obtain ⟨lo,hi⟩:=a.valMinAbs_mem_Ioc
  rcases le_total 0 a.valMinAbs with pos|neg
  · rw [abs_of_nonneg pos];omega
  · rw [abs_of_nonpos neg];omega

def angle (a : ZMod N) : ℝ := 2*Real.pi*(a.valMinAbs:ℝ)/(N:ℝ)

theorem character_angle (a : ZMod N) : stdAddChar a=Complex.exp ((angle a:ℂ)*Complex.I) := by
  rw [←a.coe_valMinAbs,stdAddChar_coe]
  congr 1
  unfold angle
  push_cast
  ring

theorem angle_absolute (a : ZMod N) : |angle a|=2*Real.pi*|(a.valMinAbs:ℝ)|/(N:ℝ) := by
  have n:0<(N:ℝ):=by exact_mod_cast NeZero.pos N
  simp only [angle,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos Real.pi_pos,abs_of_pos n]

theorem character_far (a : ZMod N) (far : (N:ℤ)≤4*|a.valMinAbs|) :
    2≤normSq (1-stdAddChar a) := by
  have n:0<(N:ℝ):=by exact_mod_cast NeZero.pos N
  have upper:2*|(a.valMinAbs:ℝ)|≤(N:ℝ):=by exact_mod_cast representative_abs a
  have lower:(N:ℝ)≤4*|(a.valMinAbs:ℝ)|:=by exact_mod_cast far
  have lo:Real.pi/2≤|angle a|:=by
    rw [angle_absolute,le_div_iff₀ n]
    nlinarith [mul_le_mul_of_nonneg_left lower Real.pi_pos.le]
  have hi:|angle a|≤Real.pi:=by
    rw [angle_absolute,div_le_iff₀ n]
    nlinarith [mul_le_mul_of_nonneg_left upper Real.pi_pos.le]
  have cos:Real.cos (angle a)≤0:=by
    have h:=Real.cos_nonpos_of_pi_div_two_le_of_le lo (show |angle a|≤Real.pi+Real.pi/2 by linarith [Real.pi_pos])
    simpa only [Real.cos_abs] using h
  have re:(stdAddChar a).re=Real.cos (angle a):=by
    rw [character_angle,Complex.exp_re]
    simp
  have unit:normSq (stdAddChar a)=1:=by
    rw [normSq_eq_norm_sq,AddChar.norm_apply]
    norm_num
  rw [normSq_sub]
  simp only [map_one,unit,one_mul,conj_re]
  rw [re]
  linarith

def centered (k : Square N) : Prop :=
  4*|k.1.valMinAbs|<(N:ℤ) ∧ 4*|k.2.valMinAbs|<(N:ℤ)

instance (k : Square N) : Decidable (centered k) :=
  inferInstanceAs (Decidable (4*|k.1.valMinAbs|<(N:ℤ) ∧ 4*|k.2.valMinAbs|<(N:ℤ)))

def lowMass (f : Square N→ℂ) : ℝ := ∑k with centered k,normSq (f k)
def highMass (f : Square N→ℂ) : ℝ := ∑k with ¬centered k,normSq (f k)

theorem mass_partition (f : Square N→ℂ) : lowMass f+highMass f=energy f := by
  exact Finset.sum_filter_add_sum_filter_not _ _ _

theorem high_frequency_bound (f : Square N→ℂ) :
    2*highMass f≤∑k,(normSq (1-stdAddChar k.1)+normSq (1-stdAddChar k.2))*normSq (f k) := by
  classical
  unfold highMass
  rw [Finset.mul_sum]
  calc
    (∑k with ¬centered k,2*normSq (f k))≤
        ∑k with ¬centered k,(normSq (1-stdAddChar k.1)+normSq (1-stdAddChar k.2))*normSq (f k):=by
      apply Finset.sum_le_sum
      intro k mem
      have bad:= (Finset.mem_filter.mp mem).2
      have bound:2≤normSq (1-stdAddChar k.1)+normSq (1-stdAddChar k.2):=by
        simp only [centered,not_and_or,not_lt] at bad
        rcases bad with left|right
        · linarith [character_far k.1 left,normSq_nonneg (1-stdAddChar k.2)]
        · linarith [character_far k.2 right,normSq_nonneg (1-stdAddChar k.1)]
      exact mul_le_mul_of_nonneg_right bound (normSq_nonneg _)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun k _ _=>mul_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) (normSq_nonneg _))

theorem tail_from_shifts (f : Square N→ℂ) :
    2*highMass (transform f)≤(N:ℝ)^2*(shiftEnergy f true+shiftEnergy f false) := by
  have bound:=high_frequency_bound (transform f)
  simp only [add_mul,Finset.sum_add_distrib] at bound
  have x:=shift_parseval f true
  have y:=shift_parseval f false
  simp only [coordinate,if_true,Bool.false_eq_true,if_false] at x y
  rw [x,y] at bound
  nlinarith

#print axioms character_far
#print axioms tail_from_shifts
end Paper7.DNNF.Explicit
