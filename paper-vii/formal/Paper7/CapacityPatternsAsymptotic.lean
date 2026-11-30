import Paper7.CapacityPatternsEntropy
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds

/-! Growth of the explicit labeled-graph capacity and its binary covering obstruction. -/

namespace Paper7.CapacityPatternsAsymptotic

open scoped BigOperators Topology symmDiff
open Filter Asymptotics
open Paper7.CapacityPatternsFinite Paper7.CapacityPatternsGraphs Paper7.CapacityPatternsEntropy

/-- A single bound on the bases in the finite capacity expression. -/
def capacityBase (w E v δ d : ℕ) :=
  max (v * δ + 1) (max E (max 2 (volume w d * v + v * 2 ^ δ)))

/-- Total exponent in the elementary common-base bound. -/
def capacityExponent (w E v δ : ℕ) := E * 2 + w + E + v * 2 ^ δ

theorem patternBudget_le_power (w E v δ d : ℕ) :
    patternBudget w E v δ d ≤ capacityBase w E v δ d ^ capacityExponent w E v δ := by
  let b := capacityBase w E v δ d
  have hports : v * δ + 1 ≤ b := le_max_left _ _
  have he : E ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have htwo : 2 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hslots : volume w d * v + v * 2 ^ δ ≤ b :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc := (Nat.choose_le_pow (volume w d * v + v * 2 ^ δ) (v * 2 ^ δ)).trans
    (Nat.pow_le_pow_left hslots _)
  unfold patternBudget layoutCount capacityExponent
  simp only [pow_add]
  exact Nat.mul_le_mul (by
    calc
      _ ≤ b ^ (E * 2) * (b ^ w * b ^ E) := Nat.mul_le_mul (Nat.pow_le_pow_left hports _)
        (Nat.mul_le_mul (Nat.pow_le_pow_left he _) (Nat.pow_le_pow_left htwo _))
      _ = _ := by simp only [b, mul_assoc]) hc

theorem log_patternBudget_le (w E v δ d : ℕ) :
    Real.log (patternBudget w E v δ d) ≤
      (capacityExponent w E v δ : ℝ) * Real.log (capacityBase w E v δ d) := by
  by_cases hz : patternBudget w E v δ d = 0
  · rw [hz, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have h := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
    (by exact_mod_cast patternBudget_le_power w E v δ d :
      (patternBudget w E v δ d : ℝ) ≤ (capacityBase w E v δ d : ℝ) ^ capacityExponent w E v δ)
  simpa only [Real.log_pow] using h

theorem volume_pos (w d : ℕ) : 0 < volume w d := by
  have h : 0 < (informationSet (Fin w) d).card := Finset.card_pos.mpr ⟨∅, by simp⟩
  simpa only [card_informationSet, Fintype.card_fin] using h

theorem choose_le_volume (w d : ℕ) : w.choose d ≤ volume w d :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ d)

theorem volume_le_polynomial (w d : ℕ) (hw : 0 < w) : volume w d ≤ (d + 1) * w ^ d := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (d + 1), w ^ d := Finset.sum_le_sum fun j hj =>
      (Nat.choose_le_pow w j).trans (Nat.pow_le_pow_right hw (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = _ := by simp

theorem power_isBigO_volume (d : ℕ) :
    (fun n : ℕ => (n:ℝ) ^ d) =O[atTop] (fun n => (volume n d : ℝ)) := by
  refine (isTheta_choose d).2.trans (IsBigO.of_bound' ?_)
  filter_upwards with n
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast choose_le_volume n d

/-- A polynomially bounded common base contributes one logarithm. A strictly
subdegree power bound on the exponent then gives a subexponential number
of predictions relative to the dth information set. -/
theorem log_budget_littleO {E V Δ : ℕ → ℕ} (d : ℕ) {a : ℝ} (ha : a < d)
    (hE : (fun n => (capacityExponent n (E n) (V n) (Δ n) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ a))
    {k : ℕ} (hB : ∀ᶠ n in atTop, capacityBase n (E n) (V n) (Δ n) d ≤ n ^ k) :
    (fun n => Real.log (patternBudget n (E n) (V n) (Δ n) d)) =o[atTop]
      (fun n => (volume n d : ℝ)) := by
  have hlog : (fun n => Real.log (patternBudget n (E n) (V n) (Δ n) d)) =O[atTop]
      (fun n => (capacityExponent n (E n) (V n) (Δ n) : ℝ) * Real.log n) := by
    apply IsBigO.of_bound (k : ℝ)
    filter_upwards [hB] with n hn
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))]
    have hbpos : 0 < capacityBase n (E n) (V n) (Δ n) d := by
      unfold capacityBase
      omega
    have hh := Real.log_le_log (by exact_mod_cast hbpos) (by exact_mod_cast hn :
      (capacityBase n (E n) (V n) (Δ n) d : ℝ) ≤ (n : ℝ) ^ k)
    rw [Real.log_pow] at hh
    exact (log_patternBudget_le ..).trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq
      (by ring))
  have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr ha)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hm := hE.mul_isLittleO hsmall
  have htarget : (fun n : ℕ => (n:ℝ) ^ a * (n:ℝ) ^ ((d:ℝ) - a)) =ᶠ[atTop]
      (fun n => (n : ℝ) ^ d) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < n), add_sub_cancel, Real.rpow_natCast]
  exact (hlog.trans_isLittleO (hm.trans_eventuallyEq htarget)).trans_isBigO (power_isBigO_volume d)

/-- From a subexponential pattern budget to a strict covering gap at every
fixed two-sided error fraction below one half. -/
theorem eventually_cover_gap {H B : ℕ → ℕ}
    (hsmall : (fun n => Real.log (H n)) =o[atTop] (fun n => (B n : ℝ)))
    (hB : ∀ n, 0 < B n) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1/2) :
    ∀ᶠ n in atTop, H n * volume (B n) ⌊q * B n⌋₊ < 2 ^ B n := by
  have hgap : 0 < Real.log 2 - Real.binEntropy q := by
    apply sub_pos.mpr (Real.binEntropy_lt_log_two.mpr ?_)
    linarith
  filter_upwards [hsmall.bound (half_pos hgap)] with n hn
  apply entropy_cover_gap (H n) (B n) _ q hq0 hq.le (Nat.floor_le (by positivity))
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  have hp : 0 < (B n : ℝ) := by exact_mod_cast hB n
  nlinarith [mul_pos hgap hp]

/-- A polylogarithmic factor in the wire budget is absorbed by any positive
power slack. The exponent of the polylogarithm is real. -/
theorem wire_envelope (E : ℕ → ℕ) (a t : ℝ) (ht : 0 < t)
    (hE : (fun n => (E n : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ) * Real.log n ^ a)) :
    ∀ᶠ n in atTop, (E n : ℝ) ≤ (n:ℝ) ^ (1 + t) := by
  have hl := (isLittleO_log_rpow_rpow_atTop a ht).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hp := (isBigO_refl (fun n : ℕ => (n:ℝ)) atTop).mul_isLittleO hl
  have hb := (hE.trans_isLittleO hp).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hb, eventually_ge_atTop 1] with n hn hn1
  change ‖(E n : ℝ)‖ ≤ 1 * ‖(n:ℝ) * (n:ℝ)^t‖ at hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul] at hn
  rwa [Real.rpow_add (by exact_mod_cast hn1 : (0:ℝ) < n), Real.rpow_one]

/-- Additive constant slack on a binary logarithmic degree becomes a constant
multiplicative table-width factor; the latter is absorbed by any positive power. -/
theorem table_envelope (Δ : ℕ → ℕ) (c D t : ℝ) (ht : 0 < t)
    (hΔ : ∀ᶠ n in atTop, (Δ n : ℝ) ≤ c * Real.logb 2 n + D) :
    ∀ᶠ n in atTop, ((2 ^ Δ n : ℕ) : ℝ) ≤ (n:ℝ) ^ (c + t) := by
  have hg := ((_root_.tendsto_rpow_atTop ht).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop
      ((2:ℝ)^D)
  filter_upwards [hΔ, hg, eventually_ge_atTop 1] with n hn hlarge hn1
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast hn1
  calc
    _ = (2:ℝ) ^ (Δ n : ℝ) := by simp
    _ ≤ (2:ℝ) ^ (c * Real.logb 2 n + D) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
    _ = (n:ℝ)^c * (2:ℝ)^D := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), mul_comm c,
        Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) hnpos]
    _ ≤ (n:ℝ)^c * (n:ℝ)^t := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hnpos.le _)
    _ = _ := (Real.rpow_add hnpos c t).symm

/-- Any common fixed polynomial bound on the wire count and table width
gives a fixed polynomial bound on all bases used in the capacity estimate. -/
theorem base_polynomial_of_envelopes {E Δ : ℕ → ℕ} (d k : ℕ)
    (h : ∀ᶠ n in atTop, E n ≤ n ^ k ∧ 2 ^ Δ n ≤ n ^ k) :
    ∃ k' : ℕ, ∀ᶠ n in atTop, capacityBase n (E n) (2 * E n + 1) (Δ n) d ≤ n ^ k' := by
  let b := d + k + 1
  refine ⟨b + b + 1, ?_⟩
  filter_upwards [h, eventually_ge_atTop (max 3 (d + 1))] with n hn hn0
  have h3 : 3 ≤ n := (le_max_left ..).trans hn0
  have hd : d + 1 ≤ n := (le_max_right ..).trans hn0
  have hnpos : 0 < n := by omega
  let m := n ^ b
  have hm : 1 ≤ m := Nat.one_le_pow _ _ hnpos
  have hbig : n^k ≤ m := Nat.pow_le_pow_right hnpos (by dsimp [b]; omega)
  have he := hn.1.trans hbig
  have ht := hn.2.trans hbig
  have hv : 2 * E n + 1 ≤ m := by
    calc
      _ ≤ 3 * n ^ k := by have h1 := Nat.one_le_pow k n hnpos; omega
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ h3
      _ = n ^ (k+1) := (pow_succ' _ _).symm
      _ ≤ m := Nat.pow_le_pow_right hnpos (by dsimp [b]; omega)
  have hδ : Δ n ≤ m := (Nat.lt_two_pow_self.le).trans ht
  have hV : volume n d ≤ m := by
    calc
      _ ≤ (d+1) * n^d := volume_le_polynomial _ _ hnpos
      _ ≤ n * n^d := Nat.mul_le_mul_right _ hd
      _ = n^(d+1) := (pow_succ' _ _).symm
      _ ≤ m := Nat.pow_le_pow_right hnpos (by dsimp [b]; omega)
  have hsq : 1 ≤ m*m := by simpa using Nat.mul_le_mul hm hm
  have hraw : capacityBase n (E n) (2*E n+1) (Δ n) d ≤ 2*(m*m) := by
    unfold capacityBase
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have := Nat.mul_le_mul hv hδ
      omega
    · exact he.trans (by nlinarith)
    · omega
    · have h1 := Nat.mul_le_mul hV hv
      have h2 := Nat.mul_le_mul hv ht
      omega
  refine hraw.trans ?_
  calc
    2 * (m*m) ≤ n * (m*m) := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ (b+b+1) := by simp only [m, pow_add, pow_one]; ring

/-- The original wire and maximum-degree schedules imply a vanishing
logarithmic capacity per information row, at the threshold d > c + 1. -/
theorem signed_budget_littleO (E Δ : ℕ → ℕ) (a c D : ℝ) (hc : 0 ≤ c) (d : ℕ)
    (hd : c + 1 < d)
    (hE : (fun n => (E n : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ) * Real.log n ^ a))
    (hΔ : ∀ᶠ n in atTop, (Δ n : ℝ) ≤ c * Real.logb 2 n + D) :
    (fun n => Real.log (patternBudget n (E n) (2 * E n + 1) (Δ n) d)) =o[atTop]
      (fun n => (volume n d : ℝ)) := by
  let t : ℝ := (d - (c + 1)) / 4
  have ht : 0 < t := by dsimp [t]; linarith
  let b : ℝ := 1 + t + (c + t)
  have hbd : b < d := by dsimp [b, t]; linarith
  have he := wire_envelope E a t ht hE
  have htable := table_envelope Δ c D t ht hΔ
  let k := ⌈max (1+t) (c+t)⌉₊
  have hexp : ∀ᶠ n in atTop, E n ≤ n ^ k ∧ 2 ^ (Δ n) ≤ n ^ k := by
    filter_upwards [he, htable, eventually_ge_atTop 1] with n h1 h2 hn
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hk := Nat.le_ceil (max (1+t) (c+t))
    have e1 := h1.trans (Real.rpow_le_rpow_of_exponent_le hn1 ((le_max_left ..).trans hk))
    have e2 := h2.trans (Real.rpow_le_rpow_of_exponent_le hn1 ((le_max_right ..).trans hk))
    rw [Real.rpow_natCast] at e1 e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  obtain ⟨k', hbase⟩ := base_polynomial_of_envelopes d k hexp
  apply log_budget_littleO d hbd (k := k') _ hbase
  apply IsBigO.of_bound 7
  filter_upwards [he, htable, eventually_ge_atTop 1] with n he' ht' hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  let x := (n:ℝ)^(1+t)
  let y := (n:ℝ)^(c+t)
  have hx : 1 ≤ x := Real.one_le_rpow hn1 (by linarith)
  have hy : 1 ≤ y := Real.one_le_rpow hn1 (by linarith)
  have hnx : (n:ℝ) ≤ x := by
    change _ ≤ (n:ℝ)^(1+t)
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hxy : x*y = (n:ℝ)^b := (Real.rpow_add hnpos _ _).symm
  have hv : ((2*E n+1:ℕ):ℝ) ≤ 3*x := by push_cast; change (E n : ℝ) ≤ x at he'; linarith
  have hp := mul_le_mul hv ht' (Nat.cast_nonneg _) (by positivity)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _),
    ← hxy]
  unfold capacityExponent
  push_cast at hp ⊢
  change ((E n : ℝ) ≤ x) at he'
  change (2 * (E n : ℝ) + 1) * 2 ^ Δ n ≤ 3*x*y at hp
  nlinarith [mul_nonneg (by linarith : 0 ≤ x) (sub_nonneg.mpr hy)]

/-- The same circuit simultaneously forces deterministic distribution error
and a bad original input for every mixture of complete networks. -/
def HardAt (K : Type*) [Field K] (w E v δ d : ℕ) (q : ℝ)
    (C : Circuit (Fin w)) : Prop :=
  (∀ (G : Layout w E v δ) (weights : Slot v δ → K),
    q * volume w d < ((tablePredicate d G weights ∆ acceptedRows d C).card : ℝ)) ∧
  (∀ (S : Type) [Fintype S] (p : S → ℝ), (∀ s, 0 ≤ p s) → (∑ s, p s = 1) →
    ∀ (G : S → Layout w E v δ) (weights : S → Slot v δ → K),
      ∃ x : Row (Fin w) d,
        q < ∑ s, if x ∈ tablePredicate d (G s) (weights s) ∆ acceptedRows d C then p s else 0)

theorem hardAt_of_cover_gap (K : Type*) [Field K] (w E v δ d : ℕ) (hw : 0 < w) (q : ℝ)
    (h : patternBudget w E v δ d * volume (volume w d) ⌊q * volume w d⌋₊ < 2 ^ volume w d) :
    ∃ C : Circuit (Fin w), C.gates ≤ (d + 1)^2 * w^d ∧ C.polynomial.totalDegree ≤ d ∧
      HardAt K w E v δ d q C := by
  classical
  let r := ⌊q * volume w d⌋₊
  obtain ⟨C, hg, hdeg, hall⟩ := concrete_signed_obstruction K w E v δ d r h
  have hr : q * volume w d < ((r+1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add_one, r] using Nat.lt_floor_add_one (q * volume w d)
  have hB : 0 < (volume w d : ℝ) := by exact_mod_cast volume_pos w d
  refine ⟨C, hg.trans ?_, hdeg, ?_, ?_⟩
  · calc
      _ ≤ ((d+1) * w^d) * (1+d) := Nat.mul_le_mul_right _ (volume_le_polynomial w d hw)
      _ = _ := by ring
  · intro G weights
    exact hr.trans_le (by exact_mod_cast Nat.succ_le_of_lt (hall G weights))
  · intro S _ p hp hnorm G weights
    letI : Nonempty (Row (Fin w) d) := ⟨⟨∅, by simp⟩⟩
    obtain ⟨x, hx⟩ := randomized_bad_row p hp hnorm
      (fun s => tablePredicate d (G s) (weights s) ∆ acceptedRows d C)
      (r+1) (fun s => hall (G s) (weights s))
    have hrows : Fintype.card (Row (Fin w) d) = volume w d := by
      simp only [Row, Fintype.card_coe, card_informationSet, Fintype.card_fin]
    rw [hrows] at hx
    refine ⟨x, (mul_lt_mul_iff_right₀ hB).mp ?_⟩
    exact ((mul_comm (volume w d : ℝ) q).trans_lt hr).trans_le hx

/-- A3 and the fixed-error part of A3b for the concrete labeled-network model.
At every sufficiently large length there is a degree-d formula with an explicit
O_d(w^d) gate budget. Every signed contraction and every randomized compiler
of the specified budgets has error strictly exceeding q. -/
theorem asymptotic_signed_obstruction (K : Type*) [Field K] (E Δ : ℕ → ℕ)
    (a c D : ℝ) (hc : 0 ≤ c) (d : ℕ) (hd : c+1 < d)
    (hE : (fun n => (E n : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ) * Real.log n ^ a))
    (hΔ : ∀ᶠ n in atTop, (Δ n : ℝ) ≤ c * Real.logb 2 n + D)
    (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1/2) :
    ∀ᶠ w in atTop, ∃ C : Circuit (Fin w), C.gates ≤ (d+1)^2 * w^d ∧
      C.polynomial.totalDegree ≤ d ∧ HardAt K w (E w) (2*E w+1) (Δ w) d q C := by
  have hs := signed_budget_littleO E Δ a c D hc d hd hE hΔ
  have hgap := eventually_cover_gap hs (fun n => volume_pos n d) hq0 hq
  filter_upwards [hgap, eventually_ge_atTop 1] with w hw hpos
  exact hardAt_of_cover_gap K _ _ _ _ _ hpos q hw

/-- The explicit additive agreement advantage of the union/Hoeffding bound.
The first argument counts all allowed output labels, rather than its bit logarithm. -/
noncomputable def agreementAdvantage (H B : ℕ) : ℝ :=
  Real.sqrt ((Real.log H + 1) / (2 * B))

theorem advantage_strict_gap (H B : ℕ) (hB : 0 < B) :
    Real.log H < 2 * (agreementAdvantage H B)^2 * B := by
  have hpos : 0 < (B : ℝ) := by exact_mod_cast hB
  have hnum := Real.log_natCast_nonneg H
  have he : 2 * (agreementAdvantage H B)^2 * B = Real.log H + 1 := by
    rw [agreementAdvantage, Real.sq_sqrt (by positivity)]
    field_simp
  linarith

theorem advantage_tendsto_zero {H B : ℕ → ℕ}
    (hs : (fun n => Real.log (H n)) =o[atTop] (fun n => (B n : ℝ)))
    (hB : Tendsto (fun n => (B n : ℝ)) atTop atTop) :
    Tendsto (fun n => agreementAdvantage (H n) (B n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 1 / (B n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hB
  have hadd := (hs.tendsto_div_nhds_zero.add h1).div_const 2
  have hroot := hadd.sqrt
  simpa only [agreementAdvantage, add_div, div_mul_eq_div_div_swap, add_zero, zero_div,
    Real.sqrt_zero] using hroot

theorem volume_tendsto_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun w => (volume w d : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun w => ?_) tendsto_natCast_atTop_atTop
  have h : w.choose 1 ≤ volume w d := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega : 1 < d + 1))
  rw [Nat.choose_one_right] at h
  exact_mod_cast h

/-- Quantitative form of A3b: the same network class is defeated up to a
vanishing, explicitly computed advantage over random guessing. -/
theorem near_half_signed_obstruction (K : Type*) [Field K] (E Δ : ℕ → ℕ)
    (a c D : ℝ) (hc : 0 ≤ c) (d : ℕ) (hd : c+1 < d)
    (hE : (fun n => (E n : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ) * Real.log n ^ a))
    (hΔ : ∀ᶠ n in atTop, (Δ n : ℝ) ≤ c * Real.logb 2 n + D) :
    let s := fun w => agreementAdvantage (patternBudget w (E w) (2*E w+1) (Δ w) d) (volume w d)
    Tendsto s atTop (𝓝 0) ∧
      ∀ᶠ w in atTop, ∃ C : Circuit (Fin w), C.gates ≤ (d+1)^2 * w^d ∧
        C.polynomial.totalDegree ≤ d ∧ HardAt K w (E w) (2*E w+1) (Δ w) d (1/2 - s w) C := by
  let H := fun w => patternBudget w (E w) (2*E w+1) (Δ w) d
  let s := fun w => agreementAdvantage (H w) (volume w d)
  have hsmall := signed_budget_littleO E Δ a c D hc d hd hE hΔ
  have hlim : Tendsto s atTop (𝓝 0) := advantage_tendsto_zero hsmall
    (volume_tendsto_atTop (by exact_mod_cast (show (1:ℝ) ≤ d by linarith)))
  refine ⟨hlim, ?_⟩
  filter_upwards [hlim.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    eventually_ge_atTop 1] with w hfrac hw
  apply hardAt_of_cover_gap K _ _ _ _ _ hw
  apply hoeffding_cover_gap (H w) (volume w d) _ (s w) (Real.sqrt_nonneg _)
  · exact Nat.floor_le (mul_nonneg (sub_nonneg.mpr hfrac.le) (Nat.cast_nonneg _))
  · exact advantage_strict_gap (H w) (volume w d) (volume_pos w d)

end Paper7.CapacityPatternsAsymptotic

#print axioms Paper7.CapacityPatternsAsymptotic.patternBudget_le_power
#print axioms Paper7.CapacityPatternsAsymptotic.log_patternBudget_le
#print axioms Paper7.CapacityPatternsAsymptotic.volume_pos
#print axioms Paper7.CapacityPatternsAsymptotic.choose_le_volume
#print axioms Paper7.CapacityPatternsAsymptotic.volume_le_polynomial
#print axioms Paper7.CapacityPatternsAsymptotic.power_isBigO_volume
#print axioms Paper7.CapacityPatternsAsymptotic.log_budget_littleO
#print axioms Paper7.CapacityPatternsAsymptotic.eventually_cover_gap
#print axioms Paper7.CapacityPatternsAsymptotic.wire_envelope
#print axioms Paper7.CapacityPatternsAsymptotic.table_envelope
#print axioms Paper7.CapacityPatternsAsymptotic.base_polynomial_of_envelopes
#print axioms Paper7.CapacityPatternsAsymptotic.signed_budget_littleO
#print axioms Paper7.CapacityPatternsAsymptotic.hardAt_of_cover_gap
#print axioms Paper7.CapacityPatternsAsymptotic.asymptotic_signed_obstruction
#print axioms Paper7.CapacityPatternsAsymptotic.advantage_strict_gap
#print axioms Paper7.CapacityPatternsAsymptotic.advantage_tendsto_zero
#print axioms Paper7.CapacityPatternsAsymptotic.volume_tendsto_atTop
#print axioms Paper7.CapacityPatternsAsymptotic.near_half_signed_obstruction
