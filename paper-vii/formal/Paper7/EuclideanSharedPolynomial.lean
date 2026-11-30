import Paper7.EuclideanLowerBounds
import Paper7.ExternalSharedLabel

/-! One common label on every half-edge has the single shared-label price
of the opposite-terminal set, with the original polynomial and its actual
slot coefficients. -/

noncomputable section

namespace Paper7.CitedEuclidean

open SignalPrice EuclideanCuts BalancedFactors
open scoped BigOperators Classical

variable {V E K : Type} [Fintype E] [Nonempty E] [DecidableEq E] [Fintype V] [DecidableEq V] [Field K]

def allPorts {I : Type} [DecidableEq I] (q : ℕ) (i : I) [Fintype I] :
    (finAxis q).ix ≃ (ports (finAxis q) Finset.univ i).ix where
  toFun a _ := a
  invFun f := f (Finset.mem_univ i)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq E] in
theorem common_packed (q : ℕ) (z : SignalPrice.Labels (terminalAxes (fun _ : E => q))) :
    pack (fun _ : E => q) (SharedLabel.table E K q) z =
      if ∃ a, ∀ i, z i = a then 1 else 0 := by
  obtain ⟨y,rfl⟩ := (labels (fun _ : E => q)).surjective z
  rw [pack_labels]
  unfold SharedLabel.table
  have iff (a : Fin q) :
      (∀ i : Ends E, labels (fun _ : E => q) y i = a) ↔ ∀ e b, y e b = a := by
    constructor
    · intro h e b
      have atEdge := h ((Fintype.equivFin E) e,b)
      change y ((Fintype.equivFin E).symm ((Fintype.equivFin E) e)) b = a at atEdge
      exact (congrArg (fun u : E => (y u b : Fin q)) ((Fintype.equivFin E).symm_apply_apply e)).symm.trans atEdge
    · intro h i
      exact h _ _
  have existence := exists_congr iff
  by_cases hit : ∃ a, ∀ e b, y e b = a
  · rw [if_pos (existence.mpr hit)]
    obtain ⟨a,ha⟩ := hit
    rw [Finset.sum_eq_single a]
    · exact if_pos ha
    · intro b _ ne
      exact if_neg fun hb => ne ((hb (Classical.arbitrary E) false).symm.trans (ha _ _))
    · simp
  · rw [if_neg fun h => hit (existence.mp h)]
    exact Finset.sum_eq_zero fun a _ => if_neg fun h => hit ⟨a,h⟩

theorem shared_polynomial_price (P : Placed K (Space E)) (p : E → Bool → V) (q : ℕ) (hq : 1 ≤ q) :
    logPrice P (fun _ : E => q) (coefficients (Fintype.card V) (SharedLabel.polynomial (K := K) p q) ∘
      slotIndex p (fun _ => q)) = EuclideanGaussian.premium E * logDim q := by
  letI : Nonempty (Fin (Fintype.card E)) := Nonempty.map (Fintype.equivFin E) inferInstance
  let e (i : Ends E) : (terminalAxes (fun _ : E => q) i).ix ≃ (ports (finAxis q) Finset.univ i).ix := allPorts q i
  have law : reindex e (pack (fun _ : E => q) (SharedLabel.table E K q)) =
      shared (finAxis q) (Finset.univ : Finset (Ends E)) := by
    funext z
    unfold reindex
    rw [common_packed]
    unfold shared
    congr 1
    apply propext
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,fun i _ => ha i⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,fun i => ha i (Finset.mem_univ i)⟩
  rw [SharedLabel.slot_coefficients, logPrice, ← reindex_price P (terminal E) (A := terminalAxes (fun _ : E => q)) e (pack _ (SharedLabel.table E K q)), law,
    P.sharedLabel _ _ _ (by simpa [finAxis] using hq) Finset.univ_nonempty,
    occupied, terminal_premium E]
  simp [finAxis]

#print axioms common_packed
#print axioms shared_polynomial_price

end Paper7.CitedEuclidean
