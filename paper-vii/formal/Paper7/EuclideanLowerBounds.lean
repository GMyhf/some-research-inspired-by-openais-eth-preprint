import Paper7.EuclideanTerminalPrices
import Paper7.AlgebraEuclideanPrice
import Paper7.ExternalCutScalarExtension
import Paper7.ExternalRepeatedCuts

/-! Weighted border flattenings, individual high-price tensors, repeated
cuts, field extension and the connected wire estimate at the physical
opposite sites. -/

noncomputable section

namespace Paper7.CitedEuclidean

open EuclideanCuts
open scoped BigOperators Classical

-- Use the original cut matrix's enumeration for its finite column space.
attribute [local instance 2000] EuclideanCuts.localFintype

variable {E K : Type*} [Fintype E] [DecidableEq E] [Nonempty E] [Field K] {V : Type*}
variable (P : Placed K (Space E))

def logPrice (q : E → ℕ) (T : Tensor q K) : ℝ := P.price (terminal E) _ (pack q T)

def actualHeight (q : E → ℕ) (T : Tensor q K) : WithBot ℝ :=
  if T = 0 then ⊥ else ↑(logPrice P q T)

def normalizedHeight (δ : ℝ) : WithBot ℝ → ℝ := WithBot.recBotCoe 0 (fun h => (2:ℝ)^(h/δ))

theorem value_all (q : E → ℕ) (T : Tensor q K) :
    (cutPrices P).value q T = normalizedHeight (EuclideanGaussian.premium E) (actualHeight P q T) := by
  by_cases zero : T = 0
  · subst T
    change (terminalPoint P).value _ (0 : Coeff K (terminalAxes q)) = _
    simp [Point.zero, actualHeight, normalizedHeight]
  · simp only [actualHeight, if_neg zero, normalizedHeight, WithBot.recBotCoe_coe]
    exact value_of_nonzero P q T zero

omit [Nonempty E] in
theorem actualHeight_eq_height (q : E → ℕ) (T : Tensor q K) :
    actualHeight P q T = height P (terminal E) _ (pack q T) := by
  by_cases zero : T = 0
  · subst T
    change (if (0 : Tensor q K) = 0 then ⊥ else _) = (if (0 : Coeff K (terminalAxes q)) = 0 then ⊥ else _)
    rw [if_pos rfl, if_pos rfl]
  · simp only [actualHeight, height, if_neg zero, if_neg (pack_nonzero zero), logPrice]

theorem original_three (q : E → ℕ) {J : Type} [Fintype J] (Y : J → Tensor q K) :
    normalizedHeight (EuclideanGaussian.premium E) (actualHeight P q (∑ j,Y j)) ≤
      ∑ j, normalizedHeight (EuclideanGaussian.premium E) (actualHeight P q (Y j)) := by
  simpa only [← value_all] using (cutPrices P).ordinary q J Y

theorem original_sublevel (q : E → ℕ) (D : Set (Tensor q K)) (T : Tensor q K) (C : ℝ)
    (border : Border D T) (cap : ∀ Z ∈ D, normalizedHeight (EuclideanGaussian.premium E) (actualHeight P q Z) ≤ C) :
    normalizedHeight (EuclideanGaussian.premium E) (actualHeight P q T) ≤ C := by
  rw [← value_all]
  exact (cutPrices P).closed q D T C border (fun Z hZ => (value_all P q Z).trans_le (cap Z hZ))

theorem original_six (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (hW : 0 < ∑ e, logDim (q e)) (cut : V → Bool) (T : Tensor q K) (R : ℕ) (hR : 1 ≤ R)
    (rank : (cutMatrix q (cutOwner p cut) T).rank ≤ R) :
    actualHeight P q T ≤ ((2 * (∑ e,logDim (q e)) -
      (max (magnitude p cut (fun e => logDim (q e)) - logDim R) 0)^2 / (∑ e, logDim (q e)) : ℝ) : WithBot ℝ) := by
  let score : ℝ := 2 * (∑ e,logDim (q e)) -
    (max (magnitude p cut (fun e => logDim (q e)) - logDim R) 0)^2 / (∑ e, logDim (q e))
  change actualHeight P q T ≤ (score : WithBot ℝ)
  by_cases zero : T = 0
  · simp [actualHeight, zero]
  · have bound : terminalValue P q T ≤ (2:ℝ) ^ (score / EuclideanGaussian.premium E) :=
      cut_value (cutPrices P) (EuclideanGaussian.premium_pos E) p q hq hW cut T R hR rank
    have values : (2:ℝ) ^ (logPrice P q T / EuclideanGaussian.premium E) ≤
        (2:ℝ) ^ (score / EuclideanGaussian.premium E) := (value_of_nonzero P q T zero).symm.trans_le bound
    have divided := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp values
    rw [actualHeight, if_neg zero, WithBot.coe_le_coe]
    exact (div_le_div_iff_of_pos_right (EuclideanGaussian.premium_pos E)).mp divided

theorem original_origin (q : E → ℕ) (hq : ∀ e, 1 ≤ q e) (hW : 0 < ∑ e,logDim (q e)) (T : Tensor q K) :
    actualHeight P q T ≤ ↑(2 * ∑ e,logDim (q e)) := by
  let endpoints (_ : E) (_ : Bool) := ()
  let cut (_ : Unit) := false
  let rank := (cutMatrix q (cutOwner endpoints cut) T).rank
  have bound := original_six P endpoints q hq hW cut T (rank+1) (by omega) (Nat.le_succ rank)
  have z : magnitude endpoints cut (fun e => logDim (q e)) = 0 := by simp [magnitude,boundary,cut]
  have nonneg : 0 ≤ logDim (rank+1) := Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.le_add_left 1 rank)
  simpa only [z,zero_sub,max_eq_right (neg_nonpos.mpr nonneg),zero_pow (by decide : 2 ≠ 0),
    zero_div,sub_zero] using bound

theorem original_G1 {J : Type} [Fintype J] (p : E → Bool → V)
    (q : E → ℕ) (hq : ∀ e,1 ≤ q e) (hW : 0 < ∑ e,logDim (q e))
    (cuts : J → V → Bool) (rank : J → ℕ) (hr : ∀ j,1 ≤ rank j)
    (T : Tensor q K) (nonzero : T ≠ 0) (ε : ℝ)
    (high : 2 * (∑ e,logDim (q e)) - ε ≤ logPrice P q T)
    (border : Border (sumClass p q cuts rank) T) :
    (2 : ℝ) ^ (-ε / EuclideanGaussian.premium E) ≤
      ∑ j, deficit (magnitude p (cuts j) (fun e => logDim (q e))) (logDim (rank j))
        (∑ e,logDim (q e)) (EuclideanGaussian.premium E) := by
  apply border_inequality (cutPrices P) (EuclideanGaussian.premium_pos E)
    p q hq hW cuts rank hr T ε _ border
  change (2 : ℝ) ^ ((2 * (∑ e, logDim (q e)) - ε) / EuclideanGaussian.premium E) ≤ terminalValue P q T
  rw [value_of_nonzero P q T nonzero]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right high (EuclideanGaussian.premium_pos E).le)

/-- Evaluate the geometric border over the chosen overfield directly. In
particular an algebraic closure can admit a decomposition or degeneration
whose summands are not defined over the starting field. -/
theorem original_G1_geometric {L : Type*} [Field L] [Algebra K L]
    (Q : Placed L (Space E)) {J : Type} [Fintype J] (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e,1 ≤ q e)
    (hW : 0 < ∑ e,logDim (q e)) (cuts : J → V → Bool) (rank : J → ℕ)
    (hr : ∀ j,1 ≤ rank j) (T : Tensor q K) (nonzero : T ≠ 0) (ε : ℝ)
    (high : 2 * (∑ e,logDim (q e)) - ε ≤ logPrice Q q (algebraMap K L ∘ T))
    (geometric : Border (sumClass p q cuts rank) (algebraMap K L ∘ T)) :
    (2 : ℝ) ^ (-ε / EuclideanGaussian.premium E) ≤
      ∑ j, deficit (magnitude p (cuts j) (fun e => logDim (q e))) (logDim (rank j))
        (∑ e,logDim (q e)) (EuclideanGaussian.premium E) := by
  have nz : (algebraMap K L ∘ T : Tensor q L) ≠ 0 := by
    intro h
    apply nonzero
    funext x
    apply (algebraMap K L).injective
    simpa only [Function.comp_apply,Pi.zero_apply,map_zero] using congrFun h x
  exact original_G1 Q p q hq hW cuts rank hr _ nz ε high geometric

/-- Apply (4) after extending the starting field, for the original cut
summands and the transported coefficient array. The height is evaluated in
the chosen target field by its one original flat. -/
theorem original_G1_extended {L : Type*} [Field L] [Algebra K L]
    (Q : Placed L (Space E)) {J : Type} [Fintype J] (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e,1 ≤ q e)
    (hW : 0 < ∑ e,logDim (q e)) (cuts : J → V → Bool) (rank : J → ℕ)
    (hr : ∀ j,1 ≤ rank j) (T : Tensor q K) (nonzero : T ≠ 0) (ε : ℝ)
    (high : 2 * (∑ e,logDim (q e)) - ε ≤ logPrice Q q (algebraMap K L ∘ T))
    (source : Border (sumClass p q cuts rank) T) :
    (2 : ℝ) ^ (-ε / EuclideanGaussian.premium E) ≤
      ∑ j, deficit (magnitude p (cuts j) (fun e => logDim (q e))) (logDim (rank j))
        (∑ e,logDim (q e)) (EuclideanGaussian.premium E) := by
  exact original_G1_geometric Q p q hq hW cuts rank hr T nonzero ε high
    (BalancedFactors.ScalarExtension.cut_border_extended p q cuts rank source)

theorem original_G1_uniform {J : Type} [Fintype J] [Nonempty J] (p : E → Bool → V)
    (q : E → ℕ) (hq : ∀ e,1 ≤ q e) (hW : 0 < ∑ e,logDim (q e))
    (cuts : J → V → Bool) (rank : J → ℕ) (hr : ∀ j,1 ≤ rank j)
    (T : Tensor q K) (nonzero : T ≠ 0) (ε B : ℝ) (R : ℕ)
    (lower : ∀ j, B ≤ magnitude p (cuts j) (fun e => logDim (q e)))
    (upper : ∀ j, rank j ≤ R)
    (high : 2 * (∑ e,logDim (q e)) - ε ≤ logPrice P q T)
    (border : Border (sumClass p q cuts rank) T) :
    B - Real.sqrt ((∑ e,logDim (q e)) *
      (ε + EuclideanGaussian.premium E * Real.logb 2 (Fintype.card J))) ≤ logDim R := by
  apply uniform_of_weighted B (logDim R) _ _ ε hW (EuclideanGaussian.premium_pos E)
    (fun j => magnitude p (cuts j) (fun e => logDim (q e))) (fun j => logDim (rank j))
    lower _ (original_G1 P p q hq hW cuts rank hr T nonzero ε high border)
  intro j
  exact Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (show 0 < rank j from hr j)) (by exact_mod_cast upper j)

include P in
theorem original_G2 {V : Type} (p : E → Bool → V) (r : V)
    (conn : ∀ v, Relation.ReflTransGen (Adj p) r v) (A : Finset (V → Bool))
    (q R b : ℕ) (hq : 2 ≤ q) (hR : 1 ≤ R) (hb : 0 < b)
    (eligible : ∀ c ∈ A, b ≤ (boundary p c).card)
    (hscale : 4 * (Fintype.card E : ℝ) * EuclideanGaussian.premium E *
      Real.logb 2 (8 * Real.exp 1 * Fintype.card E / b) ≤ logDim q)
    (border : Border (sumClass p (fun _ => q) (fun c : A => c.val) (fun _ => R))
      (wireTensor (fun _ : E => q) : Tensor (fun _ => q) K)) :
    logDim q * Real.sqrt b / 2 < logDim R :=
  connected_wire_rank (cutPrices P) (EuclideanGaussian.premium_pos E) p r conn A q R b
    hq hR Fintype.card_pos hb eligible hscale border

include P in
/-- Repeated original cuts are merged before applying the connected cut
count. The common cap pays the sum of all ranks assigned to each cut. -/
theorem original_G2_repeated {V J : Type} [Fintype J] (p : E → Bool → V) (r : V)
    (conn : ∀ v, Relation.ReflTransGen (Adj p) r v) (A : Finset (V → Bool))
    (assign : J → A) (cost : J → ℕ) (q R b : ℕ) (hq : 2 ≤ q) (hR : 1 ≤ R) (hb : 0 < b)
    (eligible : ∀ c ∈ A, b ≤ (boundary p c).card)
    (paid : ∀ a, fiberRank assign cost a ≤ R)
    (hscale : 4 * (Fintype.card E : ℝ) * EuclideanGaussian.premium E *
      Real.logb 2 (8 * Real.exp 1 * Fintype.card E / b) ≤ logDim q)
    (border : Border (sumClass p (fun _ => q) (fun j => (assign j).val) cost)
      (wireTensor (fun _ : E => q) : Tensor (fun _ => q) K)) :
    logDim q * Real.sqrt b / 2 < logDim R :=
  original_G2 P p r conn A q R b hq hR hb eligible hscale
    (merge_cut_border p _ (fun a : A => a.val) assign cost (fun _ => R) paid border)

#print axioms original_three
#print axioms original_sublevel
#print axioms original_six
#print axioms original_origin
#print axioms original_G1
#print axioms original_G1_geometric
#print axioms original_G1_extended
#print axioms original_G1_uniform
#print axioms original_G2
#print axioms original_G2_repeated

end Paper7.CitedEuclidean
