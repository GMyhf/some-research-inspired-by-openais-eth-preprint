import Paper7.CapacityPatternsAsymptotic

/-! A single family against every admissible hidden constant and polylogarithmic
wire exponent. The union includes every smaller labeled network literally, with
its own parameter type. It requires no operation that changes a contraction. -/

namespace Paper7.CapacityPatternsUniform

open scoped BigOperators Topology symmDiff
open Filter Asymptotics
open Paper7.CapacityPatterns Paper7.CapacityPatternsFinite Paper7.CapacityPatternsGraphs
open Paper7.CapacityPatternsEntropy Paper7.CapacityPatternsAsymptotic

abbrev Sizes (E v δ : ℕ) := Fin (E+1) × Fin (v+1) × Fin (δ+1)

abbrev Smaller (w E v δ : ℕ) := Σ z : Sizes E v δ, Layout w z.1 z.2.1 z.2.2

/-- Includes both the topology and the three encoded size choices. -/
def unionBudget (w E v δ d : ℕ) :=
  (capacityBase w E v δ d + 1) ^ (capacityExponent w E v δ + 3)

theorem patternBudget_mono_bound {w e V D E v δ d : ℕ} (he : e ≤ E) (hv : V ≤ v) (hδ : D ≤ δ) :
    patternBudget w e V D d ≤ (capacityBase w E v δ d + 1) ^ capacityExponent w E v δ := by
  apply (patternBudget_le_power ..).trans
  have hp := Nat.mul_le_mul hv (Nat.pow_le_pow_right (by decide : 0 < 2) hδ)
  have hbase : capacityBase w e V D d ≤ capacityBase w E v δ d := by
    unfold capacityBase
    gcongr
  have hexp : capacityExponent w e V D ≤ capacityExponent w E v δ := by
    unfold capacityExponent
    omega
  exact (Nat.pow_le_pow_left (hbase.trans (Nat.le_succ _)) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hexp)

theorem size_choices_le (w E v δ d : ℕ) (hv0 : 0 < v) :
    Fintype.card (Sizes E v δ) ≤ (capacityBase w E v δ d + 1)^3 := by
  let b := capacityBase w E v δ d
  have he : E ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hs : volume w d * v + v * 2^δ ≤ b :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hv : v ≤ b := by
    have h := Nat.mul_le_mul_left v (Nat.one_le_two_pow (n := δ))
    omega
  have htab : 2^δ ≤ v * 2^δ := by
    simpa using Nat.mul_le_mul_right (2^δ) hv0
  have hδ : δ ≤ b := Nat.lt_two_pow_self.le.trans (htab.trans (by omega))
  simpa [Sizes, b, pow_succ, Nat.mul_assoc] using
    Nat.mul_le_mul (Nat.succ_le_succ he)
      (Nat.mul_le_mul (Nat.succ_le_succ hv) (Nat.succ_le_succ hδ))

/-- Direct sum over all small layouts and all of their individually typed tables. -/
theorem all_layouts_budget (w E v δ d : ℕ) (hv : 0 < v) :
    (∑ t : Smaller w E v δ, (volume w d * (t.1.2.1 : ℕ) +
      Fintype.card (Slot t.1.2.1 t.1.2.2)).choose (Fintype.card (Slot t.1.2.1 t.1.2.2))) ≤
      unionBudget w E v δ d := by
  classical
  let b := capacityBase w E v δ d + 1
  let k := capacityExponent w E v δ
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_layout, card_slot]
  change (∑ z : Sizes E v δ, patternBudget w z.1 z.2.1 z.2.2 d) ≤ _
  calc
    _ ≤ ∑ _z : Sizes E v δ, b ^ k := Finset.sum_le_sum fun z _ =>
      patternBudget_mono_bound (by omega : z.1.val ≤ E) (by omega : z.2.1.val ≤ v)
        (by omega : z.2.2.val ≤ δ)
    _ = Fintype.card (Sizes E v δ) * b^k := by simp
    _ ≤ b^3 * b^k := Nat.mul_le_mul_right _ (size_choices_le w E v δ d hv)
    _ = _ := by rw [unionBudget, pow_add, mul_comm]

/-- The same circuit defeats every native contraction having no more than the
stated numbers of wires, vertices and ports. Its contraction is never padded. -/
theorem finite_all_layouts (K : Type*) [Field K] (w E v δ d r : ℕ) (hv : 0 < v)
    (h : unionBudget w E v δ d * volume (volume w d) r < 2^volume w d) :
    ∃ C : Circuit (Fin w), C.gates ≤ volume w d * (1+d) ∧ C.polynomial.totalDegree ≤ d ∧
      ∀ (t : Smaller w E v δ) (a : Slot t.1.2.1 t.1.2.2 → K),
        r < (tablePredicate d t.2 a ∆ acceptedRows d C).card := by
  classical
  have hr : Fintype.card (Row (Fin w) d) = volume w d := by
    simp only [Row, Fintype.card_coe, card_informationSet, Fintype.card_fin]
  have hsum := (Nat.mul_le_mul_right (volume (volume w d) r)
    (all_layouts_budget w E v δ d hv)).trans_lt h
  have hh := finite_signed_obstruction (K := K) d r (T := Smaller w E v δ)
    (H := fun t => Fin t.1.1 → Bool) (V := fun t => Fin t.1.2.1)
    (P := fun t => Slot t.1.2.1 t.1.2.2)
    (fun t => compatible t.2) (fun t => slot t.2)
    (by simpa only [hr, Fintype.card_fin] using hsum)
  simpa only [Fintype.card_fin, tablePredicate] using hh

/-- The randomized compiler may choose a different topology size on each seed. -/
def HardBelow (K : Type*) [Field K] (w E v δ d : ℕ) (q : ℝ)
    (C : Circuit (Fin w)) : Prop :=
  (∀ (t : Smaller w E v δ) (a : Slot t.1.2.1 t.1.2.2 → K),
    q * volume w d < ((tablePredicate d t.2 a ∆ acceptedRows d C).card : ℝ)) ∧
  (∀ (S : Type) [Fintype S] (p : S → ℝ), (∀ s, 0 ≤ p s) → (∑ s, p s = 1) →
    ∀ (t : S → Smaller w E v δ) (a : (s : S) → Slot (t s).1.2.1 (t s).1.2.2 → K),
      ∃ x : Row (Fin w) d, q < ∑ s, if x ∈ tablePredicate d (t s).2 (a s) ∆ acceptedRows d C then p s else 0)

theorem hardBelow_of_gap (K : Type*) [Field K] (w E v δ d : ℕ) (hw : 0 < w) (hv : 0 < v)
    (q : ℝ) (h : unionBudget w E v δ d * volume (volume w d) ⌊q * volume w d⌋₊ < 2 ^ volume w d) :
    ∃ C : Circuit (Fin w), C.gates ≤ (d+1)^2 * w^d ∧ C.polynomial.totalDegree ≤ d ∧
      HardBelow K w E v δ d q C := by
  classical
  let r := ⌊q * volume w d⌋₊
  obtain ⟨C, hg, hdeg, hall⟩ := finite_all_layouts K w E v δ d r hv h
  have hr : q * volume w d < ((r+1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add_one, r] using Nat.lt_floor_add_one (q * volume w d)
  have hB : 0 < (volume w d : ℝ) := by exact_mod_cast volume_pos w d
  refine ⟨C, hg.trans ?_, hdeg, ?_, ?_⟩
  · calc
      _ ≤ ((d+1) * w^d) * (1+d) := Nat.mul_le_mul_right _ (volume_le_polynomial w d hw)
      _ = _ := by ring
  · intro t a
    exact hr.trans_le (by exact_mod_cast Nat.succ_le_of_lt (hall t a))
  · intro S _ p hp hnorm t a
    letI : Nonempty (Row (Fin w) d) := ⟨⟨∅, by simp⟩⟩
    obtain ⟨x, hx⟩ := randomized_bad_row p hp hnorm
      (fun s => tablePredicate d (t s).2 (a s) ∆ acceptedRows d C)
      (r+1) (fun s => hall (t s) (a s))
    have hrows : Fintype.card (Row (Fin w) d) = volume w d := by
      simp only [Row, Fintype.card_coe, card_informationSet, Fintype.card_fin]
    rw [hrows] at hx
    exact ⟨x, (mul_lt_mul_iff_right₀ hB).mp (((mul_comm (volume w d : ℝ) q).trans_lt hr).trans_le hx)⟩

theorem hardAt_of_hardBelow {K : Type*} [Field K] {w E v δ e V D d : ℕ} {q : ℝ}
    {C : Circuit (Fin w)} (h : HardBelow K w E v δ d q C) (he : e ≤ E) (hv : V ≤ v) (hδ : D ≤ δ) :
    HardAt K w e V D d q C := by
  let z : Sizes E v δ := (⟨e, by omega⟩, ⟨V, by omega⟩, ⟨D, by omega⟩)
  constructor
  · intro G a
    exact h.1 ⟨z, G⟩ a
  · intro S _ p hp hnorm G a
    exact h.2 S p hp hnorm (fun s => ⟨z, G s⟩) a

/-- Fixed slack in two polynomial envelopes bounds the budget for every smaller
layout, including all three size indices. -/
theorem union_budget_littleO {E Δ : ℕ → ℕ} {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (d : ℕ) (hd : x+y < d)
    (hE : ∀ᶠ n in atTop, (E n : ℝ) ≤ (n:ℝ)^x)
    (hΔ : ∀ᶠ n in atTop, ((2^Δ n : ℕ) : ℝ) ≤ (n:ℝ)^y) :
    (fun n => Real.log (unionBudget n (E n) (2*E n+1) (Δ n) d)) =o[atTop]
      (fun n => (volume n d : ℝ)) := by
  let k := ⌈max x y⌉₊
  have hpoly : ∀ᶠ n in atTop, E n ≤ n^k ∧ 2^Δ n ≤ n^k := by
    filter_upwards [hE, hΔ, eventually_ge_atTop 1] with n he hδ hn
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hk := Nat.le_ceil (max x y)
    have e1 := he.trans (Real.rpow_le_rpow_of_exponent_le hn1 ((le_max_left ..).trans hk))
    have e2 := hδ.trans (Real.rpow_le_rpow_of_exponent_le hn1 ((le_max_right ..).trans hk))
    rw [Real.rpow_natCast] at e1 e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  let b := fun n => capacityBase n (E n) (2*E n+1) (Δ n) d+1
  let t := fun n => capacityExponent n (E n) (2*E n+1) (Δ n)+3
  obtain ⟨k', hbase⟩ := base_polynomial_of_envelopes d k hpoly
  have hlog : (fun n => Real.log (b n)) =O[atTop] (fun n : ℕ => Real.log n) := by
    apply IsBigO.of_bound (k'+1 : ℕ)
    filter_upwards [hbase, eventually_ge_atTop 2] with n hn hn2
    have hb : b n ≤ n^(k'+1) := by
      have hone := Nat.one_le_pow k' n (by omega)
      calc
        _ ≤ n^k'+1 := Nat.succ_le_succ hn
        _ ≤ n^k'*2 := by omega
        _ ≤ n^k'*n := Nat.mul_le_mul_left _ hn2
        _ = _ := (pow_succ ..).symm
    have h := Real.log_le_log (by exact_mod_cast Nat.succ_pos _ : (0:ℝ) < b n)
      (by exact_mod_cast hb : (b n : ℝ) ≤ (n:ℝ)^(k'+1))
    simpa only [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.log_pow] using h
  have hexp : (fun n => (t n : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^(x+y)) := by
    apply IsBigO.of_bound 10
    filter_upwards [hE, hΔ, eventually_ge_atTop 1] with n he hδ hn
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hnpos : 0 < (n:ℝ) := by linarith
    let X := (n:ℝ)^x
    let Y := (n:ℝ)^y
    have hX : 1 ≤ X := Real.one_le_rpow h1 (by linarith)
    have hY : 1 ≤ Y := Real.one_le_rpow h1 hy
    have hnX : (n:ℝ) ≤ X := by
      nth_rw 1 [← Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le h1 hx
    have hv : (2*(E n:ℝ)+1) ≤ 3*X := by change (E n:ℝ) ≤ X at he; linarith
    have hp := mul_le_mul hv hδ (Nat.cast_nonneg _) (by positivity)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _),
      Real.rpow_add hnpos]
    change (_:ℝ) ≤ 10*(X*Y)
    unfold t capacityExponent
    push_cast at hp ⊢
    change ((E n : ℝ) ≤ X) at he
    change (2*(E n:ℝ)+1)*2^Δ n ≤ 3*X*Y at hp
    nlinarith [mul_nonneg (by linarith : 0 ≤ X) (sub_nonneg.mpr hY)]
  have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr hd)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hm := hexp.mul_isLittleO (hlog.trans_isLittleO hsmall)
  have htarget : (fun n : ℕ => (n:ℝ)^(x+y) * (n:ℝ)^((d:ℝ)-(x+y))) =ᶠ[atTop]
      (fun n => (n:ℝ)^d) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← Real.rpow_add (by exact_mod_cast hn : (0:ℝ) < n), add_sub_cancel, Real.rpow_natCast]
  have hleft : (fun n => Real.log (unionBudget n (E n) (2*E n+1) (Δ n) d)) =
      (fun n => (t n : ℝ) * Real.log (b n)) := by
    funext n
    simp only [unionBudget, Nat.cast_pow, Real.log_pow, t, b]
  rw [hleft]
  exact (hm.trans_eventuallyEq htarget).trans_isBigO (power_isBigO_volume d)

noncomputable def wireCap (t : ℝ) (w : ℕ) := ⌊(w:ℝ)^(1+t)⌋₊

noncomputable def degreeCap (c t : ℝ) (w : ℕ) := ⌊(c+t)*Real.logb 2 w⌋₊

theorem eventually_below_caps (E Δ : ℕ → ℕ) (a c D t : ℝ) (ht : 0<t)
    (hE : (fun n => (E n : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)*Real.log n^a))
    (hΔ : ∀ᶠ n in atTop, (Δ n : ℝ) ≤ c*Real.logb 2 n+D) :
    ∀ᶠ n in atTop, E n ≤ wireCap t n ∧ Δ n ≤ degreeCap c t n := by
  have hlog := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have htlog := (Tendsto.const_mul_atTop ht hlog).eventually_ge_atTop D
  filter_upwards [wire_envelope E a t ht hE, hΔ, htlog] with n he hd hslack
  apply And.intro (Nat.le_floor he)
  apply Nat.le_floor
  change D ≤ t * Real.logb 2 n at hslack
  linarith

/-- For fixed c,d, one sequence of concrete degree-d formulas and one vanishing
advantage defeat *all* constants and polylogarithmic exponents allowed by A3.
The family is chosen before the budget schedules, their exponent and constants. -/
theorem one_family_all_constants (K : Type*) [Field K] (c : ℝ) (hc : 0 ≤ c)
    (d : ℕ) (hd : c+1 < d) :
    ∃ (C : (w : ℕ) → Circuit (Fin w)) (s : ℕ → ℝ),
      Tendsto s atTop (𝓝 0) ∧
      (∀ w, (C w).gates ≤ (d+1)^2 * w^d ∧ (C w).polynomial.totalDegree ≤ d) ∧
      ∀ (E Δ : ℕ → ℕ) (a D : ℝ),
        (fun n => (E n : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)*Real.log n^a) →
        (∀ᶠ n in atTop, (Δ n : ℝ) ≤ c*Real.logb 2 n+D) →
        ∀ᶠ w in atTop, HardBelow K w (E w) (2*E w+1) (Δ w) d (1/2-s w) (C w) := by
  classical
  let t : ℝ := (d - (c+1))/4
  have ht : 0 < t := by dsimp [t]; linarith
  let E := wireCap t
  let Δ := degreeCap c t
  let H := fun w => unionBudget w (E w) (2*E w+1) (Δ w) d
  let s := fun w => agreementAdvantage (H w) (volume w d)
  have he : ∀ᶠ n in atTop, (E n : ℝ) ≤ (n:ℝ)^(1+t) := by
    filter_upwards with n
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hδlog : ∀ᶠ n in atTop, (Δ n : ℝ) ≤ (c+t)*Real.logb 2 n+0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [add_zero]
    apply Nat.floor_le
    exact mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))
  have hδ := table_envelope Δ (c+t) 0 t ht hδlog
  have hsmall := union_budget_littleO (by linarith : 1 ≤ 1+t) (by linarith : 0 ≤ c+t+t)
    d (by dsimp [t]; linarith) he hδ
  have hlim : Tendsto s atTop (𝓝 0) := advantage_tendsto_zero hsmall
    (volume_tendsto_atTop (by exact_mod_cast (show (1:ℝ) ≤ d by linarith)))
  let good := fun (n : ℕ) (C : Circuit (Fin n)) => C.gates ≤ (d+1)^2*n^d ∧
    C.polynomial.totalDegree ≤ d ∧ HardBelow K n (E n) (2*E n+1) (Δ n) d (1/2-s n) C
  have hev : ∀ᶠ n in atTop, ∃ C, good n C := by
    filter_upwards [hlim.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
      eventually_ge_atTop 1] with n hfrac hn
    apply hardBelow_of_gap K _ _ _ _ _ hn (by omega)
    apply hoeffding_cover_gap (H n) (volume n d) _ (s n) (Real.sqrt_nonneg _)
    · exact Nat.floor_le (mul_nonneg (sub_nonneg.mpr hfrac.le) (Nat.cast_nonneg _))
    · exact advantage_strict_gap (H n) (volume n d) (volume_pos n d)
  let C := fun n => if h : ∃ C, good n C then h.choose else Circuit.const 0
  have hcirc : ∀ n, (C n).gates ≤ (d+1)^2*n^d ∧ (C n).polynomial.totalDegree ≤ d := by
    intro n
    dsimp only [C]
    split
    · rename_i h
      exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
    · simp [Circuit.gates, Circuit.polynomial]
  refine ⟨C, s, hlim, hcirc, ?_⟩
  intro E' Δ' a D hE hΔ
  filter_upwards [hev, eventually_below_caps E' Δ' a c D t ht hE hΔ] with w hw hb
  have hhard : HardBelow K w (E w) (2*E w+1) (Δ w) d (1/2-s w) (C w) := by
    dsimp only [C]
    rw [dif_pos hw]
    exact hw.choose_spec.2.2
  let liftSize : Sizes (E' w) (2*E' w+1) (Δ' w) → Sizes (E w) (2*E w+1) (Δ w) := fun z =>
    (⟨z.1, by have h := hb.1; change E' w ≤ E w at h; omega⟩,
     ⟨z.2.1, by have h := hb.1; change E' w ≤ E w at h; omega⟩,
     ⟨z.2.2, by have h := hb.2; change Δ' w ≤ Δ w at h; omega⟩)
  let liftLayout := fun (g : Smaller w (E' w) (2*E' w+1) (Δ' w)) =>
    (⟨liftSize g.1, g.2⟩ : Smaller w (E w) (2*E w+1) (Δ w))
  constructor
  · intro g weights
    exact hhard.1 (liftLayout g) weights
  · intro S _ p hp hnorm g weights
    exact hhard.2 S p hp hnorm (fun u => liftLayout (g u)) weights

end Paper7.CapacityPatternsUniform

#print axioms Paper7.CapacityPatternsUniform.patternBudget_mono_bound
#print axioms Paper7.CapacityPatternsUniform.size_choices_le
#print axioms Paper7.CapacityPatternsUniform.all_layouts_budget
#print axioms Paper7.CapacityPatternsUniform.finite_all_layouts
#print axioms Paper7.CapacityPatternsUniform.hardBelow_of_gap
#print axioms Paper7.CapacityPatternsUniform.hardAt_of_hardBelow
#print axioms Paper7.CapacityPatternsUniform.union_budget_littleO
#print axioms Paper7.CapacityPatternsUniform.eventually_below_caps
#print axioms Paper7.CapacityPatternsUniform.one_family_all_constants
