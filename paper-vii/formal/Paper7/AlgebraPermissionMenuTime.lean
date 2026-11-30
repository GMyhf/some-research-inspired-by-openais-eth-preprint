import Paper7.AlgebraPermissionMenuUpdates
import Paper7.AlgebraPermissionMenuSchedule

/-! Exact real-log time bound using the maximum *actual* trace. The
little-o corollary uses the same scale as the physical menu margin. -/
namespace Paper7.PermissionMenuTime

open Finset Filter Real Asymptotics CopyCuts PermissionUpdateTrace PermissionMenuSchedule
open scoped Classical BigOperators Topology

variable {N K:ℕ} {Q:Type} [Fintype Q] {C:Q→Port N K→Bool}
  (run:(Port N K→Bool)→List (Q×ℚ)) (tasks:(i:Fin (longest run))→(q:Q)→Local C q) (m:Q→ℕ)

theorem power {b J e r W:ℕ} (rp:0<r) (card:Fintype.card Q≤W)
    (limits:∀i q,(tasks i q).tree.depth≤b ∧ (tasks i q).width≤J)
    (margins:∀q,e≤m q) (price:1/(r:ℚ)≤PermissionUpdatePrice.total run tasks m) :
    2^e≤longest run*2^b*(W*J)*r := by
  have h : PermissionUpdatePrice.total run tasks m≤∑ _i:Fin (longest run)×Q,((2:ℚ)^b*J)*(1/(2:ℚ)^e) := by
    unfold PermissionUpdatePrice.total
    apply sum_le_sum
    intro i _
    have d : (2:ℚ)^(tasks i.1 i.2).tree.depth≤2^b := pow_le_pow_right₀ (by decide) (limits i.1 i.2).1
    have w : ((tasks i.1 i.2).width:ℚ)≤J := by exact_mod_cast (limits i.1 i.2).2
    have rel : (1:ℚ)/2^m i.2≤1/2^e := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by decide) (margins i.2))
    have value : (2:ℚ)^(tasks i.1 i.2).tree.depth * (tasks i.1 i.2).width ≤ (2:ℚ)^b*J :=
      mul_le_mul d w (Nat.cast_nonneg _) (pow_nonneg (by decide) _)
    exact mul_le_mul value rel (one_div_nonneg.mpr (pow_nonneg (by decide) _))
      (mul_nonneg (pow_nonneg (by decide) _) (Nat.cast_nonneg _))
  have t:=price.trans h
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at t
  have a : 1/(r:ℚ)≤((longest run:ℚ)*2^b*(Fintype.card Q*J))/(2:ℚ)^e := t.trans_eq (by ring)
  have f:=(div_le_div_iff₀ (by exact_mod_cast rp) (by positivity)).mp a
  rw [one_mul] at f
  have n : 2^e≤longest run*2^b*(Fintype.card Q*J)*r := by exact_mod_cast f
  exact n.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ card)))

theorem logarithm {b J e r W:ℕ} (rp:0<r) (card:Fintype.card Q≤W)
    (limits:∀i q,(tasks i q).tree.depth≤b ∧ (tasks i q).width≤J)
    (margins:∀q,e≤m q) (price:1/(r:ℚ)≤PermissionUpdatePrice.total run tasks m)
    (time:(Port N K→Bool)→ℕ) (charge:∀x,(run x).length≤time x) :
    ∃x,(run x).length=longest run ∧ (run x).length≤time x ∧
      (e:ℝ)≤logb 2 ((run x).length:ℝ)+b+logb 2 (W*J:ℕ)+logb 2 r := by
  have h:=power run tasks m rp card limits margins price
  have pos:0<longest run*2^b*(W*J)*r := (show 0<2^e by positivity).trans_le h
  have hl:0<longest run := by by_contra! zero;rw [Nat.le_zero.mp zero] at pos;simp at pos
  have hw:0<W*J := by by_contra! zero;rw [Nat.le_zero.mp zero] at pos;simp at pos
  have hl':0<(longest run:ℝ) := by exact_mod_cast hl
  have hw':0<((W*J:ℕ):ℝ) := by exact_mod_cast hw
  have r':0<(r:ℝ) := by exact_mod_cast rp
  have real_ : (2:ℝ)^e≤(longest run:ℝ)*2^b*((W*J:ℕ):ℝ)*r := by exact_mod_cast h
  have log_:=logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (pow_pos (by norm_num : (0:ℝ)<2) e) real_
  rw [logb_mul (by positivity) r'.ne',logb_mul (by positivity) hw'.ne',logb_mul hl'.ne' (by positivity),
    logb_pow,logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,mul_one] at log_
  obtain ⟨x,reaches,_⟩:=witness run time charge
  exact ⟨x,reaches,charge x,by rwa [reaches]⟩

theorem uniform_margin {N L q:ℕ} (lp:0<L) (qp:0<q) (funds:ready N L q) :
    N≤4000000000*L*margin N L q*q.sqrt ∧ ∀w,w≤q → margin N L q≤margin N L w := by
  refine ⟨(integer_margin lp qp (le_refl q) (room lp qp funds).1).2,fun w hw=>?_⟩
  exact Nat.div_le_div_left (den_mono L hw) (den_pos lp w)

theorem exponential (T:ℕ→ℕ) (scale overhead:ℕ→ℝ)
    (price:∀ᶠn:ℕ in atTop,0<T n ∧ 0≤scale n ∧ scale n/4000000000≤logb 2 (T n)+overhead n)
    (small:overhead =o[atTop] scale) :
    ∀ᶠn:ℕ in atTop,(2:ℝ)^(scale n/8000000000)≤T n := by
  filter_upwards [price,small.bound (show (0:ℝ)<1/8000000000 by norm_num)] with n base expense
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg base.2.1] at expense
  apply (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by exact_mod_cast base.1)).mp
  linarith only [base.2.2,(le_abs_self _).trans expense]

#print axioms power
#print axioms logarithm
#print axioms uniform_margin
#print axioms exponential
end Paper7.PermissionMenuTime
