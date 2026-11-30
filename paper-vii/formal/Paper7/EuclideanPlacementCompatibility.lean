import Paper7.EuclideanGlobalSignals
import Paper7.EuclideanLabelReindex
import Paper7.EuclideanPlacementWidth
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! The price on a physical Hilbert space agrees when equal sites are
grouped and when singleton factors are inserted at new points. Each charge
can be computed in the direction of the affine span of its own support. -/

noncomputable section

namespace Paper7.CitedEuclidean

open SignalPrice MaskRank FiniteHilbertChart
open scoped BigOperators Classical

variable {I J : Type} {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Field K]

abbrev Occupied (x : I → H) := Quotient (Setoid.ker x)

def index (x : I → H) (i : I) : Occupied x := Quotient.mk _ i

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem index_onto (x : I → H) : Function.Surjective (index x) :=
  fun s => Quotient.inductionOn s fun i => ⟨i,rfl⟩

instance [Fintype I] (x : I → H) : Fintype (Occupied x) := Fintype.ofSurjective (index x) (index_onto x)

def physical (x : I → H) : Occupied x ↪ H where
  toFun := Quotient.lift x (fun _ _ h => h)
  inj' a b := Quotient.inductionOn₂ a b (fun _ _ h => Quotient.sound h)

theorem grouped_sites [Fintype I] (P : Placed K H) (x : I → H) (A : Format I) (T : Coeff K A) :
    (∀ i j, index x i = index x j ↔ x i = x j) ∧
      P.price x A T = P.price (physical x) _ (group A (index x) T) :=
  ⟨fun _ _ => ⟨fun h => congrArg (physical x) h, fun h => Quotient.sound h⟩,
    P.regroup (physical x) (index x) A T⟩

theorem group_zero_iff [Fintype I] (A : Format I) (σ : I → J) (T : Coeff K A) :
    group A σ T = 0 ↔ T = 0 := by
  constructor
  · intro zero
    funext z
    exact congrFun zero (fun _ i _ => z i)
  · intro zero
    funext z
    exact congrFun zero (fun i => z (σ i) i rfl)

/-- The fixed point is chosen on the full finite set of physical sites
before the coefficient format, source labels and their multiplicities. -/
theorem one_point_for_all_groupings [Fintype J] (P : Placed K H) (x : J → H)
    (varies : ∃ i j, x i ≠ x j) :
    ∃ φ : Point K J, ∀ {L : Type} [Fintype L] (σ : L → J) (A : Format L) (T : Coeff K A),
      T ≠ 0 → P.price (x ∘ σ) A T = P.width.value (Finset.univ.image x) *
        Real.logb 2 (φ.value (fiberAxes A σ) (group A σ T)) := by
  obtain ⟨φ, eval⟩ := P.normalized x varies
  refine ⟨φ,?_⟩
  intro L _ σ A T nz
  rw [P.regroup]
  exact eval _ _ (fun zero => nz ((group_zero_iff A σ T).mp zero))

theorem fixed_height [Fintype I] (P : Placed K H) (x : I → H) (varies : ∃ i j, x i ≠ x j) :
    ∃ φ : Point K I, ∀ (A : Format I) (T : Coeff K A),
      height P x A T = if φ.value A T = 0 then ⊥ else
        ↑(P.width.value (Finset.univ.image x) * Real.logb 2 (φ.value A T)) := by
  obtain ⟨φ, eval⟩ := P.normalized x varies
  refine ⟨φ,?_⟩
  intro A T
  by_cases zero : T = 0
  · subst T
    simp [height, φ.zero]
  · have positive := zero_lt_one.trans_le (φ.one_le A T zero)
    rw [height, if_neg zero, if_neg positive.ne', eval A T zero]

def paddedAxes (A : Format I) (D : Format J) : Format (I ⊕ J) := Sum.elim A D

def padded (A : Format I) (D : Format J) (T : Coeff K A) : Coeff K (paddedAxes A D) :=
  fun z => T fun i => z (.inl i)

def paddingEquiv [Fintype I] (A : Format I) (D : Format J) [∀ j, Unique (D j).ix]
    (s : I ⊕ J) : (paddedAxes A D s).ix ≃ (fiberAxes A (Sum.inl : I → I ⊕ J) s).ix := by
  cases s with
  | inl i =>
    exact {
      toFun := fun a j h => (Sum.inl.inj h).symm ▸ a
      invFun := fun f => f i rfl
      left_inv := fun _ => rfl
      right_inv := fun f => by
        funext j h
        obtain rfl := Sum.inl.inj h
        rfl }
  | inr j =>
    exact {
      toFun := fun _ i h => nomatch h
      invFun := fun _ => (default : (D j).ix)
      left_inv := fun _ => Subsingleton.elim (α := (D j).ix) _ _
      right_inv := fun _ => by funext i h; cases h }

theorem padded_zero (A : Format I) (D : Format J) [∀ j, Unique (D j).ix] (T : Coeff K A) :
    padded A D T = 0 ↔ T = 0 := by
  constructor
  · intro zero
    funext z
    let full (s : I ⊕ J) : (paddedAxes A D s).ix := by
      cases s with
      | inl i => exact z i
      | inr j => exact (default : (D j).ix)
    exact congrFun zero full
  · intro zero
    funext z
    exact congrFun zero (fun i => z (.inl i))

theorem padded_price [Fintype I] [Fintype J] (P : Placed K H)
    (x : I ⊕ J → H) (A : Format I) (D : Format J) [∀ j, Unique (D j).ix] (T : Coeff K A) :
    P.price x _ (padded A D T) = P.price (x ∘ Sum.inl) A T := by
  rw [P.regroup, ← reindex_price P x (paddingEquiv A D)]
  rfl

theorem padded_height [Fintype I] [Fintype J] (P : Placed K H)
    (x : I ⊕ J → H) (A : Format I) (D : Format J) [∀ j, Unique (D j).ix] (T : Coeff K A) :
    height P x _ (padded A D T) = height P (x ∘ Sum.inl) A T := by
  unfold height
  by_cases zero : T = 0
  · rw [if_pos ((padded_zero A D T).mpr zero), if_pos zero]
  · rw [if_neg (fun h => zero ((padded_zero A D T).mp h)), if_neg zero, padded_price]

variable [Fintype I] [Nonempty I] [DecidableEq I]

theorem support_width_congruent (P : Placed F₂ H) (x y : I → H) (U : Finset I) (hU : U.Nonempty)
    (same : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    P.width.value (U.image x) = P.width.value (U.image y) := by
  let A := finAxis 2
  have pos : 0 < Fintype.card A.ix := by decide
  have agree := P.congruent x y _ (shared (K := F₂) A U) (shared_nonzero A U pos) same
  rw [P.sharedLabel x A U pos hU, P.sharedLabel y A U pos hU] at agree
  simpa [A,finAxis, EuclideanCuts.logDim] using agree

def centered (x : I → H) (a : I) := fun i => x i - x a

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem centered_span (x : I → H) (a : I) :
    span (centered x a) = (affineSpan ℝ (Set.range x)).direction :=
  ((direction_affineSpan ℝ (Set.range x)).trans (vectorSpan_range_eq_span_range_vsub_right ℝ x a)).symm

def affineGaussian (x : I → H) (U : Finset I) (a : U) : ℝ :=
  supportGaussian (centered x a.val) U ⟨a.val,a.property⟩

theorem physical_affine_width (P : Placed F₂ H) (x : I → H) (U : Finset I) (a : U) :
    P.width.value (U.image x) = affineGaussian x U a := by
  have same (i j : I) : dist (x i) (x j) = dist (centered x a.val i) (centered x a.val j) := by
    simp [centered, dist_eq_norm]
  exact (support_width_congruent P x (centered x a.val) U ⟨_,a.property⟩ same).trans
    (support_width P.width _ U _)

theorem affine_basepoint (P : Placed F₂ H) (x : I → H) (U : Finset I) (a b : U) :
    affineGaussian x U a = affineGaussian x U b :=
  (physical_affine_width P x U a).symm.trans (physical_affine_width P x U b)

theorem original_G5_intrinsic (P : Placed F₂ H) (x : I → H) {A : Format I} {n : ℕ} (N : Network A n) :
    height P x A N.result ≤
      ↑(∑ i, supportGaussian x (N.sites i) ⟨N.owner i,N.origin i⟩ * EuclideanCuts.logDim (Fintype.card (N.signal i).ix)) := by
  have w (i : Fin n) := support_width P.width x (N.sites i) ⟨N.owner i,N.origin i⟩
  simpa only [w] using original_G5 P x N

theorem original_G5_affine (P : Placed F₂ H) (x : I → H) {A : Format I} {n : ℕ} (N : Network A n) :
    height P x A N.result ≤
      ↑(∑ i, affineGaussian x (N.sites i) ⟨N.owner i,N.origin i⟩ * EuclideanCuts.logDim (Fintype.card (N.signal i).ix)) := by
  have w (i : Fin n) := physical_affine_width P x (N.sites i) ⟨N.owner i,N.origin i⟩
  simpa only [w] using original_G5 P x N

/-- Number a literal finite physical subset, preserving each original site
even when its ambient Hilbert space has arbitrarily large universe. -/
def siteEnumeration (S : Finset H) : Fin S.card ↪ H :=
  S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem siteEnumeration_range (S : Finset H) : Set.range (siteEnumeration S) = (S : Set H) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (S.equivFin.symm i).property
  · intro hx
    exact ⟨S.equivFin ⟨x,hx⟩,congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x,hx⟩)⟩

theorem original_G5_set (P : Placed F₂ H) (S : Finset H) (occupied : S.Nonempty)
    {A : Format (Fin S.card)} {n : ℕ} (N : Network A n) :
    height P (siteEnumeration S) A N.result ≤
      ↑(∑ i, supportGaussian (siteEnumeration S) (N.sites i) ⟨_,N.origin i⟩ *
        EuclideanCuts.logDim (Fintype.card (N.signal i).ix)) := by
  letI : Nonempty (Fin S.card) := ⟨⟨0,Finset.card_pos.mpr occupied⟩⟩
  exact original_G5_intrinsic P (siteEnumeration S) N

#print axioms siteEnumeration_range
#print axioms original_G5_set
#print axioms grouped_sites
#print axioms one_point_for_all_groupings
#print axioms fixed_height
#print axioms padded_height
#print axioms centered_span
#print axioms physical_affine_width
#print axioms original_G5_intrinsic
#print axioms original_G5_affine

end Paper7.CitedEuclidean
