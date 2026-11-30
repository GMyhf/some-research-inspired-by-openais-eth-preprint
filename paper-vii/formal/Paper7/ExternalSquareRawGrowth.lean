import Paper7.ExternalSquareRawSize

/-! Both lower-bound functions are superpolynomial and subexponential in
the actual number of table entries. The second comparison bounds the
growth of the displayed lower bound itself. -/

noncomputable section

namespace Paper7.BalancedFactors.Square.RawSize

open EuclideanCuts Filter
open scoped Topology

def Growth (f : ℝ → ℝ) : Prop :=
  (∀ C : ℝ, 0 ≤ C → ∀ᶠ w : ℝ in atTop, C*w ≤ f w) ∧
  ∀ᶠ w : ℝ in atTop, f w ≤ w^2

theorem price_growth : Growth rate := by
  refine ⟨rate_dominates,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
  have logOne : 1 ≤ logarithm w := by
    have H := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
      (by linarith : 2 ≤ 2+w)
    simpa [logarithm] using H
  have den : 1 ≤ logarithm w ^ (3/8:ℝ) := Real.one_le_rpow logOne (by norm_num)
  have num := Real.rpow_le_rpow_of_exponent_le hw (by norm_num : (5/4:ℝ) ≤ (2:ℝ))
  simpa only [Real.rpow_two] using
    (div_le_self (Real.rpow_nonneg (by linarith : 0 ≤ w) (5/4:ℝ)) den).trans num

theorem hierarchy_growth : Growth (fun w => w^(13/12:ℝ)) := by
  constructor
  · intro C _
    have tends := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)
    filter_upwards [tends.eventually_ge_atTop C,eventually_ge_atTop (1:ℝ)] with w h hw
    calc
      C * w ≤ w^(1/12:ℝ) * w := mul_le_mul_of_nonneg_right h (by linarith)
      _ = w^(13/12:ℝ) := by
        rw [← Real.rpow_add_one (by linarith : w ≠ 0)]
        norm_num
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with w hw
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hw
      (by norm_num : (13/12:ℝ) ≤ (2:ℝ))

theorem compare (f : ℝ → ℝ) (growth : Growth f) (c : ℝ) (cPos : 0 < c)
    (k : ℝ) (kNonneg : 0 ≤ k) (ε : ℝ) (εPos : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ n : ℕ, 0 < n → n+1 ≤ q →
      (entries n q : ℝ)^k ≤ (2:ℝ)^(f (logDim q)/c) ∧
      (2:ℝ)^(f (logDim q)/c) ≤ (2:ℝ)^(ε * entries n q) := by
  have grows : Tendsto logDim atTop atTop := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have tiny := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 2 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [grows.eventually (growth.1 (6*k*c) (by positivity)),grows.eventually growth.2,
    tiny.eventually_le_const (mul_pos εPos cPos),eventually_ge_atTop 2] with q big small sq hq
  intro n hn hnq
  have qPos : 0 < q := by omega
  obtain ⟨lower,upper⟩ := bounds hn qPos hnq
  have pos : 0 < entries n q := qPos.trans_le lower
  have logLe : logDim (entries n q) ≤ 6 * logDim q := by
    have L := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by exact_mod_cast pos : (0:ℝ)<entries n q) (by exact_mod_cast upper : (entries n q : ℝ) ≤ (q:ℝ)^6)
    simpa only [Real.logb_pow,Nat.cast_ofNat,logDim] using L
  have klog : logDim (entries n q) * k ≤ f (logDim q) / c := by
    apply (le_div_iff₀ cPos).mpr
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right logLe kNonneg) cPos.le]
  have upperq : (logDim q)^2 ≤ (ε*c)*(q:ℝ) := by
    change (logDim q)^2/(1*(q:ℝ)+0) ≤ ε*c at sq
    rw [one_mul,add_zero,div_le_iff₀ (by exact_mod_cast qPos)] at sq
    exact sq
  constructor
  · have eq : (2:ℝ)^(logDim (entries n q)*k) = (entries n q : ℝ)^k := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      rw [logDim,Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast pos)]
    rw [← eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) klog
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply (div_le_iff₀ cPos).mpr
    have leSize : (q:ℝ) ≤ entries n q := by exact_mod_cast lower
    nlinarith [mul_le_mul_of_nonneg_left leSize (mul_nonneg εPos.le cPos.le)]

/-- The original full square and the original scheduled subgrid obey the
same raw-input comparison for either published exponent and any positive
constant multiplying it. -/
theorem both_squares (f : ℝ → ℝ) (profile : f = rate ∨ f = fun w => w^(13/12:ℝ))
    (c : ℝ) (hc : 0 < c) (k : ℝ) (hk : 0 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ n ∈ [side (logDim q)-2+1,q-1],
      (entries n q : ℝ)^k ≤ (2:ℝ)^(f (logDim q)/c) ∧
      (2:ℝ)^(f (logDim q)/c) ≤ (2:ℝ)^(ε * entries n q) := by
  have g : Growth f := profile.elim (fun h => h ▸ price_growth) (fun h => h ▸ hierarchy_growth)
  filter_upwards [compare f g c hc k hk ε he,original_shapes] with q applies shapes
  intro n mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact applies _ shapes.1.1 shapes.1.2
  · exact applies _ shapes.2.1 shapes.2.2

#print axioms price_growth
#print axioms hierarchy_growth
#print axioms compare
#print axioms both_squares

end Paper7.BalancedFactors.Square.RawSize
