import Paper7.CapacityPatternsFinite

/-!
# A charged finite encoding of labeled tensor-network topologies

There are two ends per physical wire. An end either names one local port or has
no data vertex. Every original bit names its fixed pinning wire. An additional
mask permits unused wires to be fixed to zero, so padding the wire budget does
not multiply the contraction by the characteristic of the field. Unused vertex
ports default to false. The counting proof covers every encoding, including
encodings with repeated local ports.
-/

namespace Paper7.CapacityPatternsGraphs

open scoped BigOperators symmDiff
open Paper7.CapacityPatterns Paper7.CapacityPatternsFinite

/-- The three fields are endpoint routing, original pin locations, and enabled wires. -/
abbrev Layout (w E v δ : ℕ) :=
  ((Fin E × Bool) → Option (Fin v × Fin δ)) × (Fin w → Fin E) × (Fin E → Bool)

abbrev Slot (v δ : ℕ) := Fin v × (Fin δ → Bool)

def layoutCount (w E v δ : ℕ) :=
  (v * δ + 1) ^ (E * 2) * (E ^ w * 2 ^ E)

theorem card_layout (w E v δ : ℕ) : Fintype.card (Layout w E v δ) = layoutCount w E v δ := by
  simp [Layout, layoutCount]

theorem card_slot (v δ : ℕ) : Fintype.card (Slot v δ) = v * 2 ^ δ := by
  simp [Slot]

/-- An unpadded port is the bit of its incident wire. The definition extends
to malformed routings by taking the OR of all incident bits. -/
def portValue {w E v δ : ℕ} (G : Layout w E v δ) (y : Fin E → Bool)
    (a : Fin v) (j : Fin δ) : Bool :=
  decide (∃ h : Fin E × Bool, G.1 h = some (a, j) ∧ y h.1 = true)

theorem portValue_of_wire {w E v δ : ℕ} (G : Layout w E v δ) (y : Fin E → Bool)
    (a : Fin v) (j : Fin δ) (h : Fin E × Bool) (hh : G.1 h = some (a, j))
    (unique : ∀ h', G.1 h' = some (a, j) → h'.1 = h.1) :
    portValue G y a j = y h.1 := by
  cases hv : y h.1 with
  | false =>
    apply decide_eq_false
    rintro ⟨h', he, hy⟩
    simp [unique h' he, hv] at hy
  | true => exact decide_eq_true ⟨h, hh, hv⟩

/-- Every binary internal wiring assignment consistent with the external pins
and the padding mask is summed exactly once. -/
def compatible {w E v δ d : ℕ} (G : Layout w E v δ) (x : Row (Fin w) d) :
    Finset (Fin E → Bool) :=
  Finset.univ.filter fun y =>
    (∀ i, y (G.2.1 i) = decide (i ∈ x.1)) ∧ (∀ e, G.2.2 e = false → y e = false)

def slot {w E v δ d : ℕ} (G : Layout w E v δ) (_x : Row (Fin w) d)
    (y : Fin E → Bool) (a : Fin v) : Slot v δ :=
  (a, portValue G y a)

noncomputable def tablePredicate {K : Type*} [Field K] {w E v δ : ℕ} (d : ℕ)
    (G : Layout w E v δ) (weights : Slot v δ → K) : Finset (Row (Fin w) d) :=
  contractionPattern (compatible G) (slot G) weights

/-- Exact natural-number capacity bound for all layouts and weights. -/
def patternBudget (w E v δ d : ℕ) :=
  layoutCount w E v δ *
    (volume w d * v + v * 2 ^ δ).choose (v * 2 ^ δ)

/-- End-to-end finite A3/A3b: concrete labeled routings, actual scalar tables,
explicit low-degree circuit, degree/gate costs, and the number of disagreements. -/
theorem concrete_signed_obstruction (K : Type*) [Field K] (w E v δ d r : ℕ)
    (h : patternBudget w E v δ d * volume (volume w d) r < 2 ^ volume w d) :
    ∃ C : Circuit (Fin w), C.gates ≤ volume w d * (1 + d) ∧ C.polynomial.totalDegree ≤ d ∧
      ∀ (G : Layout w E v δ) (weights : Slot v δ → K),
        r < (tablePredicate d G weights ∆ acceptedRows d C).card := by
  classical
  have hrow : Fintype.card (Row (Fin w) d) = volume w d := by
    simp only [Row, Fintype.card_coe, card_informationSet, Fintype.card_fin]
  have hbound : (∑ _G : Layout w E v δ, (Fintype.card (Row (Fin w) d) * Fintype.card (Fin v) +
        Fintype.card (Slot v δ)).choose (Fintype.card (Slot v δ))) *
        volume (Fintype.card (Row (Fin w) d)) r < 2 ^ Fintype.card (Row (Fin w) d) := by
    simpa only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_layout,
      Fintype.card_fin, card_slot, patternBudget] using h
  simpa only [Fintype.card_fin, tablePredicate] using
    (finite_signed_obstruction (K := K) d r (@compatible w E v δ d) (@slot w E v δ d) hbound)

/-- For any mixture of full-input networks, some information row has two-sided
error at least (r+1)/B. Probability weights may be arbitrary real numbers. -/
theorem randomized_circuit_obstruction (K : Type*) [Field K] (w E v δ d r : ℕ)
    (h : patternBudget w E v δ d * volume (volume w d) r < 2 ^ volume w d) :
    ∃ C : Circuit (Fin w), C.gates ≤ volume w d * (1 + d) ∧ C.polynomial.totalDegree ≤ d ∧
      ∀ (S : Type) [Fintype S] (p : S → ℝ), (∀ s, 0 ≤ p s) → (∑ s, p s = 1) →
      ∀ (G : S → Layout w E v δ) (weights : S → Slot v δ → K),
        ∃ x : Row (Fin w) d, ((r + 1 : ℕ) : ℝ) ≤ (volume w d : ℝ) *
          ∑ s, if x ∈ tablePredicate d (G s) (weights s) ∆ acceptedRows d C then p s else 0 := by
  classical
  obtain ⟨C, hg, hd, hc⟩ := concrete_signed_obstruction K _ _ _ _ _ _ h
  refine ⟨C, hg, hd, ?_⟩
  intro S _ p hp hnorm G weights
  letI : Nonempty (Row (Fin w) d) := ⟨⟨∅, by simp⟩⟩
  have hrow : Fintype.card (Row (Fin w) d) = volume w d := by
    simp only [Row, Fintype.card_coe, card_informationSet, Fintype.card_fin]
  simpa only [hrow] using randomized_bad_row p hp hnorm
    (fun s => tablePredicate d (G s) (weights s) ∆ acceptedRows d C) (r + 1)
    (fun s => hc (G s) (weights s))

end Paper7.CapacityPatternsGraphs

#print axioms Paper7.CapacityPatternsGraphs.card_layout
#print axioms Paper7.CapacityPatternsGraphs.card_slot
#print axioms Paper7.CapacityPatternsGraphs.portValue_of_wire
#print axioms Paper7.CapacityPatternsGraphs.concrete_signed_obstruction
#print axioms Paper7.CapacityPatternsGraphs.randomized_circuit_obstruction
