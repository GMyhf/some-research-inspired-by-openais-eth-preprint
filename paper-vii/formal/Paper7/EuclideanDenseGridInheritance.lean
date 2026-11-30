import Paper7.EuclideanCitedEndpoints
import Paper7.DenseGridSuperpolynomial

/-! The same physical opposite-terminal price specializes the slot, dyadic
trace, Boolean-port, and physical-file results of revision 11. -/

noncomputable section

namespace Paper7.CitedEuclidean.DenseGrid

open Filter EuclideanCuts BalancedFactors BalancedFactors.Square Grid DenseGridPrice
open DenseGridPrice.Checkerboard ProductContraction
open scoped Topology

private def system (K : Type) [Field K] (cited : EuclideanPricesTheorem.{0,0} K)
    (n : ℕ) [Nonempty (Edge n)] : Prices (Edge n) K (EuclideanGaussian.premium (Edge n)) :=
  cutPrices (fromCitedTheorem K (Space (Edge n)) cited)

/-- Only the slot coefficients are fixed; all other coefficients are allowed. -/
theorem slot_rate (K : Type) [Field K] (cited : EuclideanPricesTheorem.{0,0} K) :
    ∀ᶠ q : ℕ in atTop,
      let w := logDim q
      let n := side w - 2 + 1
      ∀ (s : ℕ) (T : Exponents (SlotVar (@Square.ends n) (fun _ => q)) (Fintype.card (Vertex n)) → K),
        T ∘ slotIndex Square.ends (fun _ => q) = wireTensor (fun _ => q) →
        Border (binaryOutputs (SlotVar (@Square.ends n) (fun _ => q)) K (Fintype.card (Vertex n)) s) T →
        rate w / 64 ≤ logDim (s+1) := by
  filter_upwards [slot_grid_rate K] with q h
  dsimp only
  intro s
  exact h s (system K cited _)

theorem dyadic_rate (cited : EuclideanPricesTheorem.{0,0} (ZMod 2)) : ∀ᶠ w : ℕ in atTop,
    let q := ordinaryColors w
    let width := logDim q
    let n := side width - 2 + 1
    let g := graph n
    Fintype.card (Bool ⊕ Fin q) = 2^w ∧ ∀ (b p : ℕ), 0 < b → b*(n+1)^2+1 ≤ p →
      ∀ t : RationalCircuit.Trace (RawPair g.left g.right (Bool ⊕ Fin q)) ℤ,
        DenseRuns g.left g.right p b t → rate width / 128 ≤ logDim (t.length+1) := by
  filter_upwards [dyadic] with w h
  exact ⟨h.1,h.2 (system _ cited _)⟩

theorem binary_rate (cited : EuclideanPricesTheorem.{0,0} (ZMod 2)) : ∀ᶠ w : ℕ in atTop,
    let q := ordinaryColors w
    let n := side (logDim q) - 2 + 1
    let g := graph n
    ∀ (hw : 1 ≤ w) (b p : ℕ), 0 < b → max (b*(n+1)^2+1) (b+4*w+1) ≤ p →
      ∀ t : RationalCircuit.Trace (RawPair g.left g.right (Bool ⊕ Fin q)) ℤ,
        DenseBinaryContrast.Runs (bits w hw) g.left g.right p b t →
        rate (logDim q) / 128 ≤ logDim (t.length+1) := by
  filter_upwards [true_binary] with w h
  dsimp only
  intro hw
  exact h hw (system _ cited _)

open DenseGridPrice.Physical

theorem physical_separation (cited : EuclideanPricesTheorem.{0,0} (ZMod 2))
    (K d b k : ℕ) (hb : 0 < b) (p : ℕ → ℕ)
    (poly : ∀ᶠ w in atTop, p w ≤ K*(w+1)^d) (valid : ∀ᶠ w in atTop, b ≤ p w) :
    ∀ᶠ w in atTop,
      let n := gridSide w
      let g := graph n
      ∀ (hw : 1 ≤ w) (t : RationalCircuit.Trace (RawPair g.left g.right (Bool ⊕ Fin (ordinaryColors w))) ℤ)
        (values : Keys n w → FinitePrecision.Word (p w)),
        (b*D n+1 ≤ p w → DenseRuns g.left g.right (p w) b t →
          ((file n w (p w) b values).length+1)^k < t.length+1) ∧
        (max (b*D n+1) (b+4*w+1) ≤ p w →
          DenseBinaryContrast.Runs (bits w hw) g.left g.right (p w) b t →
          ((file n w (p w) b values).length+1)^k < t.length+1) := by
  filter_upwards [separation K d b k hb p poly valid] with w h
  letI : Nonempty (Edge (gridSide w)) := ⟨cornerEdge _ (Nat.zero_lt_succ _) false⟩
  exact h (system _ cited (gridSide w))

#print axioms slot_rate
#print axioms dyadic_rate
#print axioms binary_rate
#print axioms physical_separation

end Paper7.CitedEuclidean.DenseGrid
