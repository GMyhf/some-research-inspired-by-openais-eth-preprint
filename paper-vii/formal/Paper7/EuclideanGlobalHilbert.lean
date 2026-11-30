import Paper7.EuclideanPublishedSource
import Paper7.EuclideanPlacementCompatibility
import Paper7.EuclideanPlacedMasks

/-! The cited Euclidean existence theorem is explicit and has its original
order of quantification. The resulting Hilbert-space assignment is common
to every finite network, every chronological signal and every output mask. -/

noncomputable section

namespace Paper7.CitedEuclidean

open MaskRank SignalPrice EuclideanCuts
open scoped BigOperators Classical

universe u v

/-- Published Euclidean price existence at a fixed coefficient field. -/
def EuclideanPricesTheorem (K : Type u) [Field K] : Prop :=
  SpectrumLemmas K ∧
    ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H], Nonempty (PublishedPlacement.{u,v,0} K H)

def fromCitedTheorem (K : Type u) (H : Type v) [Field K] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (cited : EuclideanPricesTheorem.{u,v} K) : Placed.{u,v,0} K H :=
  (Classical.choice (cited.2 H)).toPlaced cited.1

/-- One assignment works simultaneously for all finite networks on the
ambient Hilbert space. The Gaussian support of every register is its own. -/
theorem original_G5_on_H (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (cited : EuclideanPricesTheorem.{0,v} F₂) :
    ∃ P : Placed.{0,v,0} F₂ H, ∀ {I : Type} [Fintype I] [DecidableEq I]
      (x : I → H) {A : Format I} {n : ℕ} (N : Network A n),
      height P x A N.result ≤ ↑(∑ i, supportGaussian x (N.sites i) ⟨N.owner i,N.origin i⟩ *
        logDim (Fintype.card (N.signal i).ix)) := by
  refine ⟨fromCitedTheorem F₂ H cited,?_⟩
  intro I _ _ x A n N
  cases isEmpty_or_nonempty I with
  | inl empty =>
    letI := empty
    letI : IsEmpty (Fin n) := ⟨fun i => isEmptyElim (N.owner i)⟩
    have constant : x = fun _ => (0 : H) := funext fun i => isEmptyElim i
    rw [constant, constant_height]
    by_cases zero : N.result = 0
    · rw [if_pos zero]
      exact bot_le
    · rw [if_neg zero]
      simp
  | inr occupied =>
    letI := occupied
    exact original_G5_intrinsic _ x N

open ExternalPrice.FiniteAlphabets

/-- This is the actual distributed output mask over arbitrary finite signal
alphabets, expressed using the Gaussian in each nonempty support's own span. -/
theorem cited_output_mask (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (cited : EuclideanPricesTheorem.{0,v} F₂) {I : Type} [Fintype I] [DecidableEq I] (x : I → H) {n : ℕ}
    (X : I → Type*) [∀ s, Fintype (X s)] (A : Fin n → Type*) [∀ i, Fintype (A i)]
    (owner : Fin n → I) (sites : Fin n → Finset I) (origin : ∀ i, owner i ∈ sites i)
    (gate : (i : Fin n) → X (owner i) →
      ((j : Fin n) → j < i → owner i ∈ sites j → A j) → A i)
    (i : Fin n) {B : Type} [DecidableEq B] (word : A i → Finset B) (d : Finset B) :
    height (fromCitedTheorem F₂ H cited) x (fun s => axis (X s))
      ((fun z => Word.mask d (word (runSignal X A owner sites gate z i))) ∘ (inputs X).symm) ≤
      ↑(∑ j, supportGaussian x (sites j) ⟨owner j,origin j⟩ * logDim (Fintype.card (A j))) := by
  letI : Nonempty I := ⟨owner i⟩
  let P := fromCitedTheorem F₂ H cited
  have w (j : Fin n) := support_width P.width x (sites j) ⟨owner j,origin j⟩
  simpa only [w] using original_G5_output_mask P x X A owner sites origin gate i word d

#print axioms fromCitedTheorem
#print axioms original_G5_on_H
#print axioms cited_output_mask

end Paper7.CitedEuclidean
