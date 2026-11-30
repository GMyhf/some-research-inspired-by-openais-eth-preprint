import Paper7.AlgebraEuclideanNetwork

/-! A physical bond couples exactly its two labelled ends. The same finite
sum is the sitewise linear image of the independent bond tensor, including
loops, repeated bonds, isolated suppliers and empty alphabets. -/

noncomputable section

namespace Paper7.EuclideanCuts.Routed

open scoped BigOperators Classical

variable {J S : Type*} (n : J → ℕ) (endpt : J → Bool → S)

abbrev States := (s : S) → Local n endpt s

def edgeState (y : (j : J) → Fin (n j)) : States n endpt := fun _ j _ _ => y j

def read (z : States n endpt) (j : J) : Fin (n j) := z (endpt j false) j false rfl

theorem read_edgeState (y : (j : J) → Fin (n j)) : read n endpt (edgeState n endpt y) = y := rfl

def Valid (z : States n endpt) : Prop :=
  ∀ j, z (endpt j false) j false rfl = z (endpt j true) j true rfl

theorem valid_iff (z : States n endpt) : Valid n endpt z ↔ edgeState n endpt (read n endpt z) = z := by
  constructor
  · intro good
    funext s j b h
    subst s
    cases b with
    | false => rfl
    | true => exact good j
  · rintro h j
    exact (congrFun (congrFun (congrFun (congrFun h (endpt j false)) j) false) rfl).symm.trans
      (congrFun (congrFun (congrFun (congrFun h (endpt j true)) j) true) rfl)

def bondTensor {K : Type*} [Zero K] [One K] (z : States n endpt) : K :=
  if Valid n endpt z then 1 else 0

variable [Fintype J] [Fintype S]

instance vertexFinite (s : S) : Fintype (Local n endpt s) := by
  classical
  unfold Local
  infer_instance

/-- On repeated edge labels the bond tensor is one. Every other joint
supplier state has coefficient zero. -/
theorem contract_eq_local_image {E K : Type*} [DecidableEq J] [CommSemiring K]
    (q : E → ℕ) (owner : E → Bool → S)
    (F : (s : S) → Local q owner s → Local n endpt s → K) (x : Labels q) :
    contraction q n owner endpt F x =
      ∑ z : States n endpt, bondTensor n endpt z * ∏ s, F s (fun e b _ => x e b) (z s) := by
  classical
  unfold contraction
  apply Fintype.sum_of_injective (edgeState n endpt)
  · exact Function.LeftInverse.injective (read_edgeState n endpt)
  · intro z hz
    have bad : ¬ Valid n endpt z := fun good =>
      hz ⟨read n endpt z, (valid_iff n endpt z).mp good⟩
    simp [bondTensor, bad]
  · intro y
    have good : Valid n endpt (edgeState n endpt y) := fun _ => rfl
    rw [bondTensor, if_pos good, one_mul]
    rfl

#print axioms valid_iff
#print axioms contract_eq_local_image

end Paper7.EuclideanCuts.Routed
