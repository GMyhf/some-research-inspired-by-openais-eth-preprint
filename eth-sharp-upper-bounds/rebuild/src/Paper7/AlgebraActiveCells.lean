import Paper7.AlgebraTwoLayouts

/-! A root collision certificate concerns every full pair of endpoint words.
This counts its fibres after both endpoints forget all inactive coordinates. -/

namespace Paper7.ActiveCells

open Finset SourceUnions
open scoped BigOperators Classical

theorem collision_load {x M D Δ : ℕ} (positive : 0 < D)
    (room : 2 * D ^ 2 * Δ ≤ M)
    (collision : ((x : ℚ) - (M : ℚ) / D) ^ 2 ≤ 2 * M * Δ) : D * x ≤ 2 * M := by
  have d : 0 < (D : ℚ) := by exact_mod_cast positive
  have m : (0 : ℚ) ≤ M := Nat.cast_nonneg _
  have r : (2 : ℚ) * D ^ 2 * Δ ≤ M := by exact_mod_cast room
  have q : (2 : ℚ) * M * Δ ≤ ((M : ℚ) / D) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos d)]
    nlinarith only [mul_le_mul_of_nonneg_left r m]
  have h := collision.trans q
  have upper : (x : ℚ) - (M : ℚ) / D ≤ M / D := by
    by_contra! bad
    exact (not_lt_of_ge h) ((sq_lt_sq₀ (div_nonneg m d.le)
      ((div_nonneg m d.le).trans bad.le)).mpr bad)
  have twice : (x : ℚ) ≤ (2 * M) / D := by rw [mul_div_assoc]; linarith only [upper]
  have := (le_div_iff₀ d).mp twice
  exact_mod_cast (by simpa only [mul_comm (D : ℚ) x] using this : (D : ℚ) * x ≤ 2 * M)

variable {E U W J : Type} [Fintype E] [Fintype U] [DecidableEq U] [Fintype W]
  [DecidableEq W] [Fintype J] [Nonempty J]

theorem forget (split : U ≃ W × J) (label : E → U) (cap : ℕ)
    (full : ∀ z, Fintype.card U * size label z ≤ cap) (w : W) :
    Fintype.card W * size (fun p => (split (label p)).1) w ≤ cap := by
  classical
  let loc : {p : E // (split (label p)).1 = w} ↪
      Σ j : J, {p : E // label p = split.symm (w, j)} :=
    { toFun := fun p => ⟨(split (label p.val)).2, p.val,
        split.apply_eq_iff_eq_symm_apply.mp (Prod.ext p.property rfl)⟩
      inj' := fun p q h => Subtype.ext (congrArg
        (fun z : Σ j : J, {p : E // label p = split.symm (w, j)} => z.2.val) h) }
  have index := Fintype.card_le_of_embedding loc
  rw [Fintype.card_sigma] at index
  have bound := Nat.mul_le_mul_left (Fintype.card U) index
  rw [mul_sum] at bound
  have sum := Finset.sum_le_sum (s := univ) (fun (j : J) _ => full (split.symm (w, j)))
  have joint := bound.trans sum
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_congr split, Fintype.card_prod] at joint
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card J) _ Fintype.card_pos
  simpa only [size, mul_left_comm, mul_assoc, mul_comm] using joint

def regroup (split : U ≃ W × J) : U × U ≃ (W × W) × (J × J) where
  toFun z := (((split z.1).1, (split z.2).1), ((split z.1).2, (split z.2).2))
  invFun z := (split.symm (z.1.1, z.2.1), split.symm (z.1.2, z.2.2))
  left_inv z := by simp
  right_inv z := by simp

def coordinates {I A : Type} (order : W ⊕ J ≃ I) :
    (I → A) ≃ (W → A) × (J → A) :=
  (order.symm.arrowCongr (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow W J A)

theorem active_pairs (split : U ≃ W × J) (label : E → U × U) (Δ : ℕ)
    (room : 2 * (Fintype.card (U × U)) ^ 2 * Δ ≤ Fintype.card E)
    (collision : ∀ z, ((size label z : ℚ) - (Fintype.card E : ℚ) / Fintype.card (U × U)) ^ 2
      ≤ 2 * Fintype.card E * Δ) [Nonempty U] (z : W × W) :
    Fintype.card W ^ 2 * size (fun p => ((split (label p).1).1, (split (label p).2).1)) z
      ≤ 2 * Fintype.card E := by
  have cap := forget (regroup split) label (2 * Fintype.card E)
    (fun w => collision_load Fintype.card_pos room (collision w)) z
  simpa only [Fintype.card_prod, pow_two, regroup] using cap

#print axioms collision_load
#print axioms forget
#print axioms active_pairs

end Paper7.ActiveCells
