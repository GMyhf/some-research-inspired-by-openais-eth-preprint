import Paper7.AlgebraPlacementSchedule

/-! The complete E3 sequence realizes all local and global promises,
at its printed floor-rounded square sides and native edge counts. -/

namespace Paper7.Placement.Schedule

open Filter Real CanonicalLift Filtered
open scoped Topology BigOperators

noncomputable def rate (h : ℕ) : ℝ := Real.sqrt h/(Real.logb 2 h)^(3/4:ℝ)

theorem side_estimate (c : ℝ) (hc : 0<c) :
    ∀ᶠh : ℕ in atTop, c/8*rate h≤(side c h:ℝ) ∧ (side c h:ℝ)≤c*rate h := by
  filter_upwards [eventual_parameters c hc 1,eventually_ge_atTop 4] with h hh h4
  have he := effective_bounds h (by omega)
  have hn : (4:ℝ)≤h := by exact_mod_cast h4
  have hw : 0≤width h := by linarith [he.1]
  have hu : 0<(h:ℝ) := by linarith
  let B := (Real.logb 2 h)^(3/4:ℝ)
  let D := denominator h
  let F := c*Real.sqrt (width h)/D
  have hs : 1≤Real.logb 2 h := by
    simpa [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using
      Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ)≤h)
  have hBounds : Real.logb 2 h≤Real.logb 2 (2+width h) ∧ Real.logb 2 (2+width h)≤2*Real.logb 2 h := by
    refine ⟨Real.logb_le_logb_of_le (by norm_num) hu (by linarith [he.1]),?_⟩
    have hk := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith : 0<2+width h)
      (by linarith [he.2] : 2+width h≤2*h)
    rw [Real.logb_mul (by norm_num) hu.ne',Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hk
    linarith
  have hb : 0<B := Real.rpow_pos_of_pos (by linarith) _
  have hBD : B≤D := Real.rpow_le_rpow (by linarith) hBounds.1 (by norm_num)
  have hDB : D≤2*B := by
    calc
      _ ≤ (2*Real.logb 2 h)^(3/4:ℝ) := Real.rpow_le_rpow (by linarith [hBounds.1]) hBounds.2 (by norm_num)
      _ = (2:ℝ)^(3/4:ℝ)*B := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ _ := by
        gcongr
        calc (2:ℝ)^(3/4:ℝ) ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _=2 := Real.rpow_one _
  have hd := hb.trans_le hBD
  have hpos : 0≤F := div_nonneg (by positivity) hd.le
  have hl := Nat.floor_le hpos
  have ht := Nat.lt_floor_add_one F
  have hr : (4:ℝ)≤⌊F⌋₊ := by exact_mod_cast hh.1
  have hf : F/2≤⌊F⌋₊ := by linarith
  have hsqrt : Real.sqrt h/2≤Real.sqrt (width h) := by
    apply Real.le_sqrt_of_sq_le; nlinarith [Real.sq_sqrt (Nat.cast_nonneg h),he.1]
  constructor
  · calc
      c/8*rate h=(c*(Real.sqrt h/2))/(2*(2*B)) := by dsimp [rate,B]; ring
      _ ≤ (c*Real.sqrt (width h))/(2*D) := by gcongr
      _ = F/2 := by dsimp [F]; ring
      _ ≤ _ := hf
  · apply hl.trans
    change c*Real.sqrt (width h)/D≤c*(Real.sqrt h/B)
    rw [←mul_div_assoc]
    gcongr; exact he.2

theorem source_sequence (c : ℝ) (hc : 0<c) (b : ℕ) :
    ∀ᶠh : ℕ in atTop,
    let R := side c h
    let n := R-3
    let Z := stateSum (Square.wire n h) (Square.weights n h) h b
    n+3=R ∧ Fintype.card (Square.V n)=R^2 ∧
    Fintype.card (Square.Wire n h)=2*h*R*(R-1) ∧
    rootActive (Square.size n h) ∧ (4*h:ℝ)≤(Square.size n h:ℝ)^(9/10:ℝ) ∧
    creation h b≤6*Square.size n h ∧ Z≠0 ∧ padicValNat 2 Z=b*R^2 ∧
    (Z:ZMod (2^creation h b))≠0 ∧
    Factors (Square.centerTable n h b (ZMod (2^creation h b))) 1 ∧
    ∀p k, creation h b<p → Factors (Square.centerTable n h b (ZMod (2^p))) k → q h≤k := by
  filter_upwards [eventual_parameters c hc b] with h hh
  obtain ⟨hR,hsize,hmass,hb,hpos⟩ := hh
  let n := side c h-3
  have hn : n+3=side c h := by dsimp [n]; omega
  obtain ⟨hstop,hdeg,hp⟩ := Square.source_budgets n h b (by dsimp [n]; omega) hpos hb (hn ▸ hsize)
  obtain ⟨h0,hv,hvis⟩ := Square.state n h b
  obtain ⟨hcard,hwire,_,_⟩ := Square.cardinalities n h (Square.center n)
  have hbound : b*(n+3)^2<creation h b := by rw [hn]; unfold creation; omega
  have h1 := (Square.rank_jump n h b (creation h b+1) (by omega)).1
  refine ⟨hn,hcard.trans (congrArg (·^2) hn),?_,hstop,hdeg,hp,h0,?_,hvis hbound,h1,?_⟩
  · rw [hwire,Square.size,←hn]; simp
  · rw [←hn]; exact hv
  · intro p k hp; exact (Square.rank_jump n h b p hp).2 k

#print axioms side_estimate
#print axioms source_sequence

end Paper7.Placement.Schedule
