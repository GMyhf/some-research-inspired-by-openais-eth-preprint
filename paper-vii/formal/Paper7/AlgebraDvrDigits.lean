import Paper7.AlgebraGeometric
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Complete DVR residue grids and unramified digit extensions. The
single-digit law follows from the kernel of the actual quotient map.
The ideal norm gives the sizes of all finite power quotients. -/

namespace Paper7.SmallBall

open scoped BigOperators
open IsDiscreteValuationRing

abbrev DVRWord (O : Type*) [CommRing O] [IsLocalRing O] (T : ℕ) :=
  O ⧸ IsLocalRing.maximalIdeal O ^ T

variable {O A : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

theorem dvr_word_card (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (t : ℕ) : Nat.card (DVRWord O t) = Nat.card (IsLocalRing.ResidueField O)^t :=
  cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field O)

noncomputable instance dvrWordFintype (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] (t : ℕ) :
    Fintype (DVRWord O t) := by
  haveI : Finite (DVRWord O t) := Nat.finite_of_card_ne_zero (by
    rw [dvr_word_card]
    exact pow_ne_zero _ Nat.card_pos.ne')
  exact Fintype.ofFinite _

theorem word_zero_iff {π : O} (hπ : Irreducible π) (t : ℕ) (x : O) :
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^t) x = 0 ↔ π^t ∣ x := by
  rw [Ideal.Quotient.eq_zero_iff_mem,(irreducible_iff_uniformizer π).mp hπ,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton]

private def truncVal (T : ℕ) (x : ℕ∞) : ℕ := ENat.recTopCoe T (fun n => min T n) x

private theorem le_truncVal (T a : ℕ) (ha : a ≤ T) (x : ℕ∞) :
    a ≤ truncVal T x ↔ (a : ℕ∞) ≤ x := by
  cases x using ENat.recTopCoe <;> simp [truncVal,ha]

private theorem truncVal_add (T : ℕ) (x y : ℕ∞) :
    truncVal T (x+y) = min T (truncVal T x+truncVal T y) := by
  cases x using ENat.recTopCoe <;> cases y using ENat.recTopCoe <;>
    simp only [truncVal,ENat.recTopCoe_top,ENat.recTopCoe_coe,top_add,add_top,← ENat.coe_add] <;> omega

noncomputable def digitVal {T : ℕ} (lift : DVRWord O T → O) (z : DVRWord O T) : ℕ :=
  truncVal T (addVal O (lift z))

private theorem chance_surjective_zero {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hs : Function.Surjective f) :
    chance (fun x => f x = 0) = (Fintype.card H : ℚ)⁻¹ := by
  rw [chance_mass,mass_card]
  change (Nat.card f.ker : ℚ) / Fintype.card G = (Fintype.card H : ℚ)⁻¹
  have h := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hs).toEquiv,
    Nat.card_eq_fintype_card (α:=G),Nat.card_eq_fintype_card (α:=H)] at h
  have hq : (Fintype.card G : ℚ) = (Fintype.card H : ℚ)*Nat.card f.ker := by exact_mod_cast h
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (Fintype.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  rw [hq,mul_comm]

/-- The complete-representative property is the only assumption on the
chosen lifts. No one-digit probability is supplied. -/
theorem digit_geometric_law [Finite (IsLocalRing.ResidueField O)] {π : O} (hπ : Irreducible π)
    {T : ℕ} (lift : DVRWord O T → O)
    (hlift : ∀ z, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z) = z)
    (a : ℕ) (ha : a ≤ T) :
    chance (fun z => a ≤ digitVal lift z) = (Nat.card (IsLocalRing.ResidueField O) : ℚ)⁻¹^a := by
  let f : DVRWord O T →+* DVRWord O a := Ideal.Quotient.factor (Ideal.pow_le_pow_right ha)
  have hz (z : DVRWord O T) : a ≤ digitVal lift z ↔ f z = 0 := by
    rw [digitVal,le_truncVal T a ha,← hπ.addVal_pow a,addVal_le_iff_dvd,
      ← word_zero_iff hπ a,← Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right ha),
      hlift]
  have hs : Function.Surjective f := Ideal.Quotient.factor_surjective _
  simp only [hz]
  calc
    _ = (Fintype.card (DVRWord O a) : ℚ)⁻¹ := chance_surjective_zero f.toAddMonoidHom hs
    _ = _ := by rw [← Nat.card_eq_fintype_card,dvr_word_card,Nat.cast_pow,inv_pow]

theorem ramification_one_valuation (φ : O →+* A) {π : O}
    (hπ : Irreducible π) (hφ : Irreducible (φ π)) (x : O) :
    addVal A (φ x) = addVal O x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨n,u,hu⟩ := eq_unit_mul_pow_irreducible hx hπ
  rw [hu,map_mul,map_pow,addVal_def' u hπ]
  exact addVal_def' (Units.map φ.toMonoidHom u) hφ n

/-- Actual map of the two finite-level coefficient and digit rings. -/
noncomputable def digitMap (φ : O →+* A) {π : O}
    (hπ : Irreducible π) (hφ : Irreducible (φ π)) (T : ℕ) :
    DVRWord O T →+* DVRWord A T :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp φ) (by
    intro x hx
    change Ideal.Quotient.mk _ (φ x) = 0
    apply (word_zero_iff hφ _ _).mpr
    have hd : π^T ∣ x := (word_zero_iff hπ _ _).mp (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    simpa using map_dvd φ hd)

theorem mapped_pivot_product {S R C : Type*} [CommRing R] [CommRing C]
    (f : R →+* C) (g : S → R) (ms : List ℕ) (p : Indices ms) (x : Inputs S ms) :
    f (pivotProduct g ms p x) = pivotProduct (fun s => f (g s)) ms p x := by
  induction ms with
  | nil => simp [pivotProduct]
  | cons m ms ih => exact (map_mul f _ _).trans (congrArg (_ * ·) (ih p.2 x.2))

private theorem dvr_pivot_trunc (T : ℕ) (lift : DVRWord O T → O)
    (ms : List ℕ) (p : Indices ms) (x : Inputs (DVRWord O T) ms) :
    truncVal T (addVal O (pivotProduct lift ms p x)) = min T (pivotWeight (digitVal lift) ms p x) := by
  induction ms with
  | nil => simp [pivotProduct,pivotWeight,truncVal]
  | cons m ms ih =>
    rcases p with ⟨i,j⟩
    rcases x with ⟨y,x⟩
    rw [pivotProduct,addVal_mul,truncVal_add,ih]
    change min T (digitVal lift (y i)+min T (pivotWeight (digitVal lift) ms j x)) = min T (digitVal lift (y i)+pivotWeight (digitVal lift) ms j x)
    omega

theorem pivot_product_zero_iff (φ : O →+* A) {π : O} (hπ : Irreducible π)
    (hφ : Irreducible (φ π)) (T : ℕ) (lift : DVRWord O T → O)
    (hlift : ∀ z, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z) = z)
    (ms : List ℕ) (p : Indices ms) (x : Inputs (DVRWord O T) ms) :
    pivotProduct (digitMap φ hπ hφ T) ms p x = 0 ↔ T ≤ pivotWeight (digitVal lift) ms p x := by
  have hd (z : DVRWord O T) : digitMap φ hπ hφ T z =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A^T) (φ (lift z)) := by
    rw [← hlift z]
    exact congrArg (fun v => Ideal.Quotient.mk _ (φ (lift v))) (hlift z).symm
  have hm : pivotProduct (digitMap φ hπ hφ T) ms p x =
      Ideal.Quotient.mk _ (φ (pivotProduct lift ms p x)) := by
    rw [mapped_pivot_product φ lift,mapped_pivot_product]
    exact congrArg (fun g => pivotProduct g ms p x) (funext hd)
  rw [hm,word_zero_iff hφ,← addVal_le_iff_dvd,hφ.addVal_pow,
    ramification_one_valuation φ hπ hφ,← le_truncVal T T le_rfl,dvr_pivot_trunc]
  simp

/-- Sharp finite-precision bound for a primitive set-multilinear table.
Both the finite-digit sub-DVR and the coefficient DVR are explicit. -/
theorem dvr_small_ball [Finite (IsLocalRing.ResidueField O)]
    (φ : O →+* A) {π : O} (hπ : Irreducible π) (hφ : Irreducible (φ π))
    (T : ℕ) (lift : DVRWord O T → O)
    (hlift : ∀ z, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z) = z)
    (ms : List ℕ) (c : Indices ms → DVRWord A T) (p : Indices ms) (hc : c p = 1) :
    chance (fun x => eval (digitMap φ hπ hφ T) ms c x = 0) ≤
      exactTail (Nat.card (IsLocalRing.ResidueField O) : ℚ)⁻¹ ms.length T := by
  let f := digitMap φ hπ hφ T
  have h := product_extremizer f ms c p ⊥
  simp only [f,Submodule.mem_bot,hc,mul_one,pivot_product_zero_iff φ hπ hφ T lift hlift] at h
  rw [← pivot_geometric_tail _ _ T (digit_geometric_law hπ lift hlift) ms p T le_rfl]
  rw [chance_mass,chance_mass]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

#print axioms dvr_word_card
#print axioms digit_geometric_law
#print axioms ramification_one_valuation
#print axioms pivot_product_zero_iff
#print axioms dvr_small_ball

end Paper7.SmallBall
