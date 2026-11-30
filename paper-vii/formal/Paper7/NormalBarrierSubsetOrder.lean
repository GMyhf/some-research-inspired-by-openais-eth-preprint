import Paper7.NormalBarrierCodes
import Mathlib.Data.Fintype.EquivFin

/-! A concrete common inclusion-compatible order for both axes of
the 2^k by 2^k matching submatrix. -/

noncomputable section
namespace Paper7.NormalBarrier.Crossing
open Isolation
variable {I:Type*} [Fintype I] [DecidableEq I]

def index (U:Finset I) : Fin (2^Fintype.card I) :=
  ⟨code (U.map (Fintype.equivFin I).toEmbedding),code_lt _⟩

omit [DecidableEq I] in
theorem index_monotone {U T:Finset I} (h:U⊆T) : index U≤index T := by
  change code _≤code _
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.map_subset_map.mpr h) fun _ _ _ => Nat.zero_le _

def order (I:Type*) [Fintype I] [DecidableEq I] : Finset I≃Fin (2^Fintype.card I) :=
  Equiv.ofBijective index ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro U T eq
    apply Finset.map_injective (Fintype.equivFin I).toEmbedding
    exact code_injective _ (congrArg Fin.val eq),by simp⟩)

theorem below {i j:Fin (2^Fintype.card I)} (small:j<i) :
    ¬(order I).symm i⊆(order I).symm j := by
  intro h
  have le := index_monotone h
  change order I ((order I).symm i)≤order I ((order I).symm j) at le
  exact small.not_ge (by simpa using le)

end Paper7.NormalBarrier.Crossing

#print axioms Paper7.NormalBarrier.Crossing.below
