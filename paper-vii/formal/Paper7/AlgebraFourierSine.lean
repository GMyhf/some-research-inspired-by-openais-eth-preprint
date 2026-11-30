import Paper7.AlgebraFourierProtocol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The exact signed mass of the midpoints of an even regular polygon. -/

namespace Paper7.FourierSine

open scoped BigOperators Real

noncomputable def step (H : ℕ) : ℝ := π/(2*H)
noncomputable def sample (H k : ℕ) : ℝ := Real.sin ((2*k+1)*step H)
noncomputable def mean (H : ℕ) : ℝ := 2/(2*H*Real.sin (step H))

theorem step_mul {H : ℕ} (h : 0<H) : (2*(H:ℝ))*step H=π := by
  have : (H:ℝ)≠0 := by positivity
  dsimp [step]; field_simp

theorem step_pos {H : ℕ} (h : 0<H) : 0<step H := by
  dsimp [step]; positivity

theorem positive {H k : ℕ} (hk : k<H) : 0<sample H k := by
  have hH : 0<H := by omega
  have he := step_mul hH
  have hs := step_pos hH
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hk' : (2*(k:ℝ)+1)<2*H := by exact_mod_cast (by omega : 2*k+1<2*H)
    simpa [he] using (mul_lt_mul_of_pos_right hk' hs)

theorem shift (H k : ℕ) (h : 0<H) : sample H (H+k) = -sample H k := by
  dsimp only [sample]; rw [←Real.sin_add_pi]
  congr 1; push_cast; rw [← step_mul h]; ring

theorem sign_sample (j k : ℕ) (hk : k<2^(j+1)) :
    FourierProtocol.sign (k.testBit j)*sample (2^j) k=|sample (2^j) k| := by
  by_cases h : k<2^j
  · rw [Nat.testBit_lt_two_pow h,abs_of_pos (positive h)]
    simp [FourierProtocol.sign]
  · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    subst k
    have h₁ : a<2^j := by rw [pow_succ] at hk; omega
    rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow h₁,shift _ _ (Nat.two_pow_pos _)]
    simp [FourierProtocol.sign,abs_of_pos (positive h₁)]

private theorem telescope (H k : ℕ) :
    2*Real.sin (step H)*sample H k=
    Real.cos (2*(k:ℝ)*step H)-Real.cos (2*((k+1:ℕ):ℝ)*step H) := by
  let z := (2*(k:ℝ)+1)*step H
  have h₀ : 2*(k:ℝ)*step H=z-step H := by dsimp [z]; ring
  have h₁ : 2*((k+1:ℕ):ℝ)*step H=z+step H := by dsimp [z]; push_cast; ring
  rw [h₀,h₁,Real.cos_sub,Real.cos_add]
  change 2*Real.sin (step H)*Real.sin z=_
  ring

theorem positive_sum {H : ℕ} (h : 0<H) :
    Real.sin (step H)*(∑k∈Finset.range H,sample H k)=1 := by
  have hh : 2*Real.sin (step H)*(∑k∈Finset.range H,sample H k)=2 := by
    rw [Finset.mul_sum]
    simp_rw [telescope]
    rw [Finset.sum_range_sub' (fun k : ℕ => Real.cos (2*(k:ℝ)*step H))]
    norm_num [step_mul h]
  linarith

theorem sum_abs {H : ℕ} (h : 0<H) :
    (∑k∈Finset.range (H+H),|sample H k|)=(2*H)*mean H := by
  have ht := positive_sum h
  have hp : 0<Real.sin (step H) := by simpa [sample] using (positive (k:=0) h)
  rw [Finset.sum_range_add]
  simp_rw [shift _ _ h,abs_neg]
  have hz : (∑k∈Finset.range H,|sample H k|)=∑k∈Finset.range H,sample H k :=
    Finset.sum_congr rfl (fun k hk => abs_of_pos (positive (Finset.mem_range.mp hk)))
  rw [hz]
  dsimp only [mean]; field_simp; nlinarith

theorem mean_lower {H : ℕ} (h : 0<H) : 2/π≤mean H := by
  have hs : 0<Real.sin (step H) := by simpa [sample] using (positive (k:=0) h)
  have hq : 0<2*(H:ℝ) := by positivity
  apply (div_le_div_iff₀ Real.pi_pos (mul_pos hq hs)).mpr
  have he := step_mul h
  have hb := mul_le_mul_of_nonneg_left (Real.sin_le (step_pos h).le) hq.le
  linarith

#print axioms mean_lower
#print axioms sign_sample
#print axioms positive_sum
#print axioms sum_abs

end Paper7.FourierSine
