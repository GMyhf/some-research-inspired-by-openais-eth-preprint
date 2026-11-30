import Paper7.AlgebraLargeGrid
import Paper7.ExternalExpansionRate
import Paper7.EuclideanLowerBounds
import Paper7.ExternalBalancedStrata
import Paper7.ExternalScalarExtension
import Paper7.ExternalSquareRawGrowth

/-! The scheduled square and the full square use the actual price on the
opposite terminals of the scheduled subgrid in the original coefficient field. -/

noncomputable section

namespace Paper7.BalancedFactors.Square.Cited

open EuclideanCuts EuclideanGaussian Filter Grid CitedEuclidean
open scoped Topology

/-- Original ceiling and floor schedule at every sufficiently large edge alphabet. -/
theorem original_grid_rate (K : Type) [Field K]
    (euclidean : ∀ n : ℕ, Nonempty (Placed K (Space (Edge n)))) : ∀ᶠ q : ℕ in atTop,
    let w := logDim q
    let n := side w - 2 + 1
    ∀ s : ℕ,
      Border (binaryOutputs (SlotVar (@ends n) (fun _ => q)) K (Fintype.card (Vertex n)) s)
        (coefficients (Fintype.card (Vertex n)) (graphPolynomial ends (fun _ => q))) →
      rate w / 64 ≤ logDim (s + 1) := by
  filter_upwards [grid_rate K] with q h
  dsimp only
  intro s border
  exact h s (cutPrices (Classical.choice (euclidean (side (logDim q) - 2 + 1)))) border

/-- Original q-by-q input, original degree-component border and explicit 1/128 constant. -/
theorem original_full_grid_rate (K : Type) [Field K]
    (euclidean : ∀ n : ℕ, Nonempty (Placed K (Space (Edge n)))) : ∀ᶠ q : ℕ in atTop,
    ∀ s : ℕ,
      Border (binaryOutputs (SlotVar (@ends (q - 1)) (fun _ => q)) K (Fintype.card (Vertex (q - 1))) s)
        (coefficients (Fintype.card (Vertex (q - 1))) (graphPolynomial ends (fun _ => q))) →
      rate (logDim q) / 128 ≤ logDim (s + 1) := by
  filter_upwards [full_grid_rate K] with q h
  intro s border
  exact h s (cutPrices (Classical.choice (euclidean (side (logDim q) - 2 + 1)))) border

#print axioms original_grid_rate
#print axioms original_full_grid_rate

end Paper7.BalancedFactors.Square.Cited

namespace Paper7.BalancedFactors.Cited

open EuclideanCuts EuclideanGaussian CitedEuclidean
open scoped BigOperators Classical

variable {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E] [Field K]
    (P : Placed K (Space E))

include P

/-- The actual log price of the original graph-polynomial slot coefficient
equals twice the heterogeneous total wire width. -/
theorem graph_polynomial_log_price (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e) :
    logPrice P q (coefficients (Fintype.card V) (graphPolynomial p q : Poly _ K) ∘ slotIndex p q) =
      2 * ∑ e, logDim (q e) := by
  rw [graph_coefficients]
  exact independent_terminal_price P q hq

/-- The weighted circuit obstruction on the original heterogeneous graph
polynomial, with the source's true binary operation count and free affine leaves. -/
theorem original_wire_circuit (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (width : 0 < ∑ e, logDim (q e)) (hd : 2 ≤ Fintype.card V) (s : ℕ)
    (border : Border (binaryOutputs (SlotVar p q) K (Fintype.card V) s)
      (coefficients (Fintype.card V) (graphPolynomial p q))) :
    1 ≤ ∑ U : eligible V (Fintype.card V), deficit (magnitude p (color U.val) (fun e => logDim (q e)))
      (logDim (3 * s + 1)) (∑ e,logDim (q e)) (premium E) := by
  apply wire_inequality (cutPrices P) (premium_pos E) p q hq width _ _ (fun _ => by omega)
  exact graph_border p q hq hd _ (binary_border _ _ _ _ border)

/-- The conditional transfer retains the actual high-price premise on the
slot projection of the original target and the authentic binary border program. -/
theorem original_priced_circuit (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (width : 0 < ∑ e, logDim (q e)) (hd : 2 ≤ Fintype.card V) (s : ℕ)
    (T : Exponents (SlotVar p q) (Fintype.card V) → K) (ε : ℝ) (nz : T ∘ slotIndex p q ≠ 0)
    (high : 2 * (∑ e, logDim (q e)) - ε ≤ logPrice P q (T ∘ slotIndex p q))
    (border : Border (binaryOutputs (SlotVar p q) K (Fintype.card V) s) T) :
    (2 : ℝ) ^ (-ε / premium E) ≤ ∑ U : eligible V (Fintype.card V),
      deficit (magnitude p (color U.val) (fun e => logDim (q e))) (logDim (3 * s + 1))
        (∑ e,logDim (q e)) (premium E) := by
  apply original_G1 P p q hq width _ _ (fun _ => by omega) _ nz ε high
  exact circuit_border p q hq hd _ _ (binary_border _ _ _ _ border)

/-- The finer bound at line 70 uses an actual common vector of retained
register counts. The border target is simultaneously in the closure of
genuine binary computations with this exact vector. Groups of size zero
contribute no summand. -/
theorem original_retained_wire_circuit (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (width : 0 < ∑ e, logDim (q e)) (hd : 2 ≤ Fintype.card V) (s : ℕ)
    (border : Border (binaryOutputs (SlotVar p q) K (Fintype.card V) s)
      (coefficients (Fintype.card V) (graphPolynomial p q))) :
    ∃ m : Profiles.Shape (Fintype.card V) (3*s+1),
      (∑ j, (m j).val ≤ (3*s+1)*(Fintype.card V+1)) ∧
      Border (Profiles.binarySourceStratum p q hd s m)
        (coefficients (Fintype.card V) (graphPolynomial p q : Poly _ K)) ∧
      1 ≤ ∑ U : Profiles.live (V := V) (fun j => (m j).val),
        deficit (magnitude p (color U.val.val) (fun e => logDim (q e))) (logDim (m (grade U.val)).val)
          (∑ e,logDim (q e)) (premium E) := by
  obtain ⟨m,hm,slots⟩ := Profiles.binary_stratum p q hq hd s _ border
  rw [graph_coefficients] at slots
  exact ⟨m,(Profiles.represented_vector p q hd s m _ hm).2,hm,wire_inequality (cutPrices P) (premium_pos E) p q hq width _ _
    (fun U => U.property) slots⟩

/-- On an already graded original program the sharpened weighted bound
uses its genuinely retained gates. Their counts sum to at most the number
of input, constant and arithmetic registers of this same program. -/
theorem original_homogeneous_wire (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (width : 0 < ∑ e, logDim (q e)) (hd : 2 ≤ Fintype.card V) {n : ℕ}
    (prog : SLP (AffineLeaf (SlotVar p q) K) K n) (out : Fin n)
    (degree : Fin n → ℕ) (valid : Profiles.Syntactic.typed Subtype.val prog degree)
    (graph : coefficients (Fintype.card V) (values prog Subtype.val out) =
      coefficients (Fintype.card V) (graphPolynomial p q)) :
    (∑ j, Profiles.Gates.count prog Subtype.val out hd j ≤ n) ∧
    1 ≤ ∑ U : Profiles.live (V := V) (Profiles.Gates.count prog Subtype.val out hd),
      deficit (magnitude p (color U.val.val) (fun e => logDim (q e)))
        (logDim (Profiles.Gates.count prog Subtype.val out hd (grade U.val)))
        (∑ e,logDim (q e)) (premium E) := by
  obtain ⟨total,slots⟩ := Profiles.original_homogeneous_ranks p q hq hd prog out degree valid
  rw [graph,graph_coefficients] at slots
  exact ⟨total,wire_inequality (cutPrices P) (premium_pos E) p q hq width _ _
    (fun U => U.property) (fun _ vanishes => vanishes _ slots)⟩

/-- A legal degree assignment is required only along the actual output's
input paths. Dead registers of arbitrary syntactic degrees contribute no cost. -/
theorem original_ancestral_wire (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (width : 0 < ∑ e, logDim (q e)) (hd : 2 ≤ Fintype.card V) {n : ℕ}
    (prog : SLP (AffineLeaf (SlotVar p q) K) K n) (out : Fin n) (degree : Fin n → ℕ)
    (valid : Profiles.Syntactic.Output.typedThrough Subtype.val prog {out} degree)
    (graph : coefficients (Fintype.card V) (values prog Subtype.val out) =
      coefficients (Fintype.card V) (graphPolynomial p q)) :
    ∃ m : mid (Fintype.card V) → ℕ, (∑ j, m j ≤ (Profiles.Syntactic.Output.used prog {out}).card) ∧
      1 ≤ ∑ U : Profiles.live (V := V) m,
        deficit (magnitude p (color U.val.val) (fun e => logDim (q e)))
          (logDim (m (grade U.val))) (∑ e,logDim (q e)) (premium E) := by
  obtain ⟨m,cost,slots⟩ := Profiles.original_through_output_ranks p q hq hd prog out degree valid
  rw [graph,graph_coefficients] at slots
  exact ⟨m,cost,wire_inequality (cutPrices P) (premium_pos E) p q hq width _ _
    (fun U => U.property) (fun _ vanishes => vanishes _ slots)⟩

/-- The bounded-degree expanding family at its original dyadic alphabet
schedule, with its actual degree-component border and fixed expansion constants. -/
theorem Expansion.original_circuit_rate (p : E → Bool → V) (root : V)
    (conn : ∀ v, Relation.ReflTransGen (Adj p) root v) (A κ : ℝ) (hA : 1 ≤ A)
    (hk : 0 < κ) (hkA : κ ≤ A) (b : ℕ) (hb : 0 < b) (hd : 16 ≤ Fintype.card V)
    (edges : (Fintype.card E : ℝ) ≤ A * Fintype.card V) (cuts : κ * Fintype.card V ≤ b)
    (expand : ∀ U ∈ eligible V (Fintype.card V), b ≤ (boundary p (color U)).card) (s : ℕ)
    (border : let q := Expansion.alphabet A κ (Fintype.card V)
      Border (binaryOutputs (SlotVar p (fun _ => q)) K (Fintype.card V) s)
        (coefficients (Fintype.card V) (graphPolynomial p (fun _ => q)))) :
    let w := logDim (Expansion.alphabet A κ (Fintype.card V))
    w ^ (3 / 2 : ℝ) ≤ 4 * Real.sqrt ((Expansion.cost A κ + 1) / κ) *
      (Square.logarithm w) ^ (1 / 4 : ℝ) * logDim (s+1) :=
  Expansion.circuit_rate p root conn A κ hA hk hkA b hb hd edges cuts expand s (cutPrices P) border

/-- Every integer alphabet in the stated interval uses the original Euclidean
price and the degree-component border of the graph polynomial at that alphabet. -/
theorem Expansion.original_alphabet_rate (p : E → Bool → V) (root : V)
    (conn : ∀ v, Relation.ReflTransGen (Adj p) root v) (A κ D : ℝ) (hA : 1 ≤ A)
    (hk : 0 < κ) (hD : 0 < D) (b : ℕ) (hb : 0 < b) (hd : 16 ≤ Fintype.card V)
    (edges : (Fintype.card E : ℝ) ≤ A * Fintype.card V) (cuts : κ * Fintype.card V ≤ b)
    (expand : ∀ U ∈ eligible V (Fintype.card V), b ≤ (boundary p (color U)).card) (q s : ℕ) (hq : 2 ≤ q)
    (lower : Expansion.cost A κ * Fintype.card V * Real.sqrt (Square.logarithm (Fintype.card V)) ≤ logDim q)
    (upper : logDim q ≤ D * Fintype.card V * Real.sqrt (Square.logarithm (Fintype.card V)))
    (border : Border (binaryOutputs (SlotVar p (fun _ => q)) K (Fintype.card V) s)
      (coefficients (Fintype.card V) (graphPolynomial p (fun _ => q)))) :
    (logDim q) ^ (3 / 2 : ℝ) ≤ 4 * Real.sqrt (D / κ) * (Square.logarithm (logDim q)) ^ (1 / 4 : ℝ) *
      logDim (s + 1) := by
  let d := Fintype.card V
  have hd' : 16 ≤ d := hd
  obtain ⟨U, _, size⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := (d + 1) / 2)
    (by rw [Finset.card_univ]; change (d + 1) / 2 ≤ d; omega)
  have balanced : U ∈ eligible V (Fintype.card V) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change d < 3 * U.card ∧ 3 * U.card ≤ 2 * d
    rw [size]
    omega
  have count : b ≤ Fintype.card E := (expand U balanced).trans (Finset.card_le_univ _)
  have density : κ * (Fintype.card V : ℝ) ≤ A * Fintype.card V :=
    cuts.trans ((show (b : ℝ) ≤ Fintype.card E by exact_mod_cast count).trans edges)
  have positive : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  exact Expansion.circuit_rate_at_scale p root conn A κ D hA hk (le_of_mul_le_mul_right density positive)
    hD b hb hd edges cuts expand q s hq lower upper (cutPrices P) border

#print axioms graph_polynomial_log_price
#print axioms original_wire_circuit
#print axioms original_priced_circuit
#print axioms original_retained_wire_circuit
#print axioms original_homogeneous_wire
#print axioms original_ancestral_wire
#print axioms Expansion.original_circuit_rate
#print axioms Expansion.original_alphabet_rate

end Paper7.BalancedFactors.Cited
