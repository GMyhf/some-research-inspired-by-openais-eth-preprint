import Paper7.OrdinaryMenuPaddedOwnedReadout

/-! Exact total costs for complete scalar and jet readouts, using the
same route margins and the same actual owner maps. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.OwnedReadout
open Finset RouteBias
open scoped Classical BigOperators

theorem scaled_price_total {N u v d b C : ℕ} (J : Fin b → ℕ)
    (scale : ∀ q : Coordinates u v,
      N ≤ 30720000 * margins N 3840 q * (3840 * RouteBias.width q).sqrt)
    (coordinates : Fintype.card (Coordinates u v) ≤ 40 * Nat.clog 2 N)
    (lower : 1 ≤ (C : ℚ) * price N u v d J) :
    2 ^ logarithmicMargin N ≤ C * (d + ∑ j, J j) := by
  let q : Index d J → Coordinates u v := fun i =>
    match i with
    | .inl _ => .inr 0
    | .inr _ => .inl 0
  have sum_price :
      (∑ i : Index d J, (C : ℚ) / (2 : ℚ) ^ margins N 3840 (q i)) =
        (C : ℚ) * price N u v d J := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [q, margins,
      RouteBias.width, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, price]
    rw [← sum_mul, ← sum_mul]
    ring
  have bound := logarithmic_total (margins N 3840) q (fun _ => C)
    scale coordinates (lower.trans_eq sum_price.symm)
  have costs : (∑ _ : Index d J, C) = C * (d + ∑ j, J j) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    rw [← sum_mul]
    ring
  exact bound.trans_eq costs

theorem price_total {N u v d b : ℕ} (J : Fin b → ℕ)
    (scale : ∀ q : Coordinates u v,
      N ≤ 30720000 * margins N 3840 q * (3840 * RouteBias.width q).sqrt)
    (coordinates : Fintype.card (Coordinates u v) ≤ 40 * Nat.clog 2 N)
    (lower : 1 ≤ price N u v d J) :
    2 ^ logarithmicMargin N ≤ d + ∑ j, J j := by
  simpa only [one_mul] using scaled_price_total (C := 1) J scale coordinates
    (by simpa only [Nat.cast_one, one_mul] using lower)

theorem promise_total {N u v d b : ℕ} (J : Fin b → ℕ)
    (scale : ∀ q : Coordinates u v,
      N ≤ 30720000 * margins N 3840 q * (3840 * RouteBias.width q).sqrt)
    (coordinates : Fintype.card (Coordinates u v) ≤ 40 * Nat.clog 2 N)
    (lower : 1 / ((N / 6 : ℕ) + 1 : ℚ) ≤ price N u v d J) :
    2 ^ logarithmicMargin N ≤ (N / 6 + 1) * (d + ∑ j, J j) := by
  apply scaled_price_total J scale coordinates
  have positive : (0 : ℚ) < ((N / 6 : ℕ) + 1 : ℚ) := by positivity
  have bound := (div_le_iff₀ positive).mp lower
  simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using bound

end Paper7.OrdinaryMenuCore.Padded.OwnedReadout
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedReadout.scaled_price_total
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedReadout.price_total
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedReadout.promise_total
