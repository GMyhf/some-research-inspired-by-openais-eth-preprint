import Paper7.FinitePrecisionSmithSolutions

/-! Exact linear identifiability of a selected solution at any requested subprecision. -/

namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators Matrix
open Matrix

variable {p n : ℕ}

private theorem read_parameter (B : Rect p n n) (b row : Fin n → Word p)
    (t : Fin (canonical B).form.k → Word p) :
    row ⬝ᵥ parameter B b t = row ⬝ᵥ parameter B b 0 +
      (fun i => (row ᵥ* (canonical B).form.innerInv) i * freedom B i) ⬝ᵥ t := by
  simp only [parameter,dotProduct_mulVec]
  simp only [dotProduct,Pi.zero_apply,mul_zero,add_zero,
    mul_add,Finset.sum_add_distrib,mul_assoc]

theorem linear_readout {S : Type*} [CommRing S] (φ : Word p →+* S) (B : Rect p n n)
    (b row : Fin n → Word p) (ok : Compatible B b) :
    (∀ x, B *ᵥ x = b → φ (row ⬝ᵥ x) = φ (row ⬝ᵥ parameter B b 0)) ↔
    ∀ i, φ ((row ᵥ* (canonical B).form.innerInv) i * freedom B i) = 0 := by
  rw [nonlinear_readout B b ok (fun x => φ (row ⬝ᵥ x))]
  constructor
  · intro h i
    have ht := h (Pi.single i 1)
    rw [read_parameter,dotProduct_single_one,map_add] at ht
    exact add_eq_left.mp ht
  · intro h t
    rw [read_parameter,map_add]
    apply add_eq_left.mpr
    simp only [dotProduct,map_sum,map_mul]
    apply Finset.sum_eq_zero
    intro i _
    simpa only [map_mul] using congrArg (fun a : S => a * φ (t i)) (h i) |>.trans (zero_mul _)

theorem low_bits {k : ℕ} (hk : k≤p) (B : Rect p n n) (b row : Fin n → Word p)
    (ok : Compatible B b) :
    (∀ x, B *ᵥ x = b → narrow hk (row ⬝ᵥ x) = narrow hk (row ⬝ᵥ parameter B b 0)) ↔
    ∀ i, narrow hk ((row ᵥ* (canonical B).form.innerInv) i * freedom B i) = 0 :=
  linear_readout (narrow hk) B b row ok

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.low_bits
