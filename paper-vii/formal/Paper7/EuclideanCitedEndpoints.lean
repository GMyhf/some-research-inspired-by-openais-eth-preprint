import Paper7.EuclideanGlobalHilbert
import Paper7.EuclideanTwoSites
import Paper7.EuclideanCircuitPrices
import Paper7.EuclideanComputationTransfer
import Paper7.EuclideanSharedPolynomial

/-! The geometric existence input is visible in the theorem type. It is
Theorem 1.1 of Euclidean prices together with its cited general tensor
lemmas. The original Paper VII conclusions above are proved from this
global assignment. -/

noncomputable section

namespace Paper7.CitedEuclidean

open MaskRank SignalPrice EuclideanCuts
open scoped BigOperators Classical

universe e k l v

theorem joint_terminal_value {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (P : Placed F₂ (Space E)) (q : E → ℕ) (T : Tensor q F₂) :
    (cutPrices P).value q T =
      (by
        letI : Nonempty (Fin (Fintype.card E)) := Nonempty.map (Fintype.equivFin E) inferInstance
        exact (signalCopies P (terminal E) terminals_vary).value (terminalAxes q) (pack q T)) := rfl

theorem cited_two_site_matrix {K : Type k} {H : Type e} [Field K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (cited : EuclideanPricesTheorem.{k,e} K) (x : Bool → H) {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J K) :
    height (fromCitedTheorem K H cited) x _ (TwoSites.asTensor M) = if M.rank = 0 then ⊥ else
      ((dist (x false) (x true) * Real.logb 2 M.rank : ℝ) : WithBot ℝ) :=
  TwoSites.matrix_height _ x M

/-- The finite signal inequality and the exact rectangular readout price
hold for one assignment at every placement of the given Hilbert space. -/
theorem network_and_two_site (H : Type e) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (cited : EuclideanPricesTheorem.{0,e} F₂) :
    ∃ P : Placed.{0,e,0} F₂ H,
      (∀ {I : Type} [Fintype I] [DecidableEq I] (x : I → H) {A : Format I} {n : ℕ} (N : Network A n),
        height P x A N.result ≤ ↑(∑ i, supportGaussian x (N.sites i) ⟨N.owner i,N.origin i⟩ *
          logDim (Fintype.card (N.signal i).ix))) ∧
      (∀ {I J : Type} [Fintype I] [Fintype J] (x : Bool → H) (M : Matrix I J F₂),
        height P x _ (TwoSites.asTensor M) = TwoSitePrice.price (dist (x false) (x true)) M) := by
  obtain ⟨P,hn⟩ := original_G5_on_H H cited
  exact ⟨P,hn,fun {_ _} _ _ x M => TwoSites.matrix_price P x M⟩

/-- The spectral choice is simultaneous over fields' finite formats and
actual output placements. The G1 price hypothesis uses this same assignment. -/
theorem original_G1_from_cited {E : Type e} {K : Type k} {V : Type v} [Fintype E] [DecidableEq E] [Nonempty E] [Field K]
    (cited : EuclideanPricesTheorem.{k,e} K) {J : Type} [Fintype J] (p : E → Bool → V)
    (q : E → ℕ) (hq : ∀ e, 1 ≤ q e) (hW : 0 < ∑ e,logDim (q e))
    (cuts : J → V → Bool) (rank : J → ℕ) (hr : ∀ j, 1 ≤ rank j)
    (T : Tensor q K) (nonzero : T ≠ 0) (ε : ℝ)
    (high : 2 * (∑ e,logDim (q e)) - ε ≤ logPrice (fromCitedTheorem K (Space E) cited) q T)
    (border : Border (sumClass p q cuts rank) T) :
    (2:ℝ)^(-ε / EuclideanGaussian.premium E) ≤
      ∑ j, deficit (magnitude p (cuts j) (fun e => logDim (q e))) (logDim (rank j))
        (∑ e, logDim (q e)) (EuclideanGaussian.premium E) :=
  original_G1 _ p q hq hW cuts rank hr T nonzero ε high border

/-- The target may acquire its degeneration only after extension of scalars.
The existence input is at the field of that geometric degeneration. -/
theorem original_geometric_border_from_cited {E : Type e} {K : Type k} {L : Type l} {V : Type v} [Fintype E] [DecidableEq E]
    [Nonempty E] [Field K] [Field L] [Algebra K L] (cited : EuclideanPricesTheorem.{l,e} L)
    {J : Type} [Fintype J] (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (hW : 0 < ∑ e,logDim (q e)) (cuts : J → V → Bool) (rank : J → ℕ) (hr : ∀ j, 1 ≤ rank j)
    (T : Tensor q K) (nonzero : T ≠ 0) (ε : ℝ)
    (high : 2 * (∑ e,logDim (q e)) - ε ≤ logPrice (fromCitedTheorem L (Space E) cited) q
      (algebraMap K L ∘ T))
    (geometric : Border (sumClass p q cuts rank) (algebraMap K L ∘ T)) :
    (2:ℝ)^(-ε / EuclideanGaussian.premium E) ≤
      ∑ j, deficit (magnitude p (cuts j) (fun e => logDim (q e))) (logDim (rank j))
        (∑ e, logDim (q e)) (EuclideanGaussian.premium E) :=
  original_G1_geometric (fromCitedTheorem L (Space E) cited) p q hq hW cuts rank hr T nonzero ε high geometric

theorem original_G2_from_cited {E : Type e} {K : Type k} [Fintype E] [DecidableEq E] [Nonempty E] [Field K]
    (cited : EuclideanPricesTheorem.{k,e} K) {V : Type} (p : E → Bool → V) (r : V)
    (conn : ∀ v, Relation.ReflTransGen (Adj p) r v) (A : Finset (V → Bool))
    (q R b : ℕ) (hq : 2 ≤ q) (hR : 1 ≤ R) (hb : 0 < b)
    (eligible : ∀ c ∈ A, b ≤ (boundary p c).card)
    (scale : 4 * (Fintype.card E : ℝ) * EuclideanGaussian.premium E *
      Real.logb 2 (8 * Real.exp 1 * Fintype.card E / b) ≤ logDim q)
    (border : Border (sumClass p (fun _ => q) (fun c : A => c.val) (fun _ => R))
      (wireTensor (fun _ : E => q) : Tensor (fun _ => q) K)) :
    logDim q * Real.sqrt b / 2 < logDim R :=
  original_G2 (fromCitedTheorem K (Space E) cited) p r conn A q R b hq hR hb eligible scale border

/-- Each repeated cut keeps its multiplicity and rank until the local
fiber sum is taken, before the connected-graph bound is applied. -/
theorem original_repeated_cuts_from_cited {E : Type e} {K : Type k} [Fintype E] [DecidableEq E] [Nonempty E] [Field K]
    (cited : EuclideanPricesTheorem.{k,e} K) {V J : Type} [Fintype J] (p : E → Bool → V) (r : V)
    (conn : ∀ v, Relation.ReflTransGen (Adj p) r v) (A : Finset (V → Bool))
    (assign : J → A) (cost : J → ℕ) (q R b : ℕ) (hq : 2 ≤ q) (hR : 1 ≤ R) (hb : 0 < b)
    (eligible : ∀ c ∈ A, b ≤ (boundary p c).card) (paid : ∀ a, fiberRank assign cost a ≤ R)
    (scale : 4 * (Fintype.card E : ℝ) * EuclideanGaussian.premium E *
      Real.logb 2 (8 * Real.exp 1 * Fintype.card E / b) ≤ logDim q)
    (border : Border (sumClass p (fun _ => q) (fun j => (assign j).val) cost)
      (wireTensor (fun _ : E => q) : Tensor (fun _ => q) K)) :
    logDim q * Real.sqrt b / 2 < logDim R :=
  original_G2_repeated (fromCitedTheorem K (Space E) cited) p r conn A assign cost q R b
    hq hR hb eligible paid scale border

#print axioms fromCitedTheorem
#print axioms original_G5_on_H
#print axioms cited_two_site_matrix
#print axioms network_and_two_site
#print axioms joint_terminal_value
#print axioms original_geometric_border_from_cited
#print axioms original_repeated_cuts_from_cited
#print axioms original_G1_from_cited
#print axioms original_G2_from_cited

end Paper7.CitedEuclidean

namespace Paper7.BalancedFactors.Square.Cited

open Paper7.CitedEuclidean EuclideanCuts EuclideanGaussian Filter Grid
open scoped Topology

/-- Both square bounds come from the named existence theorem over the
coefficient field of the degree-component border. -/
theorem square_rates_from_cited (K : Type) [Field K] (cited : EuclideanPricesTheorem.{0,0} K) :
    (∀ᶠ q : ℕ in atTop,
      let w := logDim q
      let n := side w - 2 + 1
      ∀ s : ℕ, Border (binaryOutputs (SlotVar (@ends n) (fun _ => q)) K (Fintype.card (Vertex n)) s)
          (coefficients (Fintype.card (Vertex n)) (graphPolynomial ends (fun _ => q))) →
        rate w / 64 ≤ logDim (s + 1)) ∧
    (∀ᶠ q : ℕ in atTop, ∀ s : ℕ,
      Border (binaryOutputs (SlotVar (@ends (q - 1)) (fun _ => q)) K (Fintype.card (Vertex (q - 1))) s)
          (coefficients (Fintype.card (Vertex (q - 1))) (graphPolynomial ends (fun _ => q))) →
        rate (logDim q) / 128 ≤ logDim (s + 1)) :=
  ⟨original_grid_rate K (fun n => ⟨fromCitedTheorem K (Space (Edge n)) cited⟩),
   original_full_grid_rate K (fun n => ⟨fromCitedTheorem K (Space (Edge n)) cited⟩)⟩

#print axioms square_rates_from_cited

end Paper7.BalancedFactors.Square.Cited
