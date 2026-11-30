import Paper7.NativeDfsMaskedWeights

/-! The legal-only sweep spends its rejected-prefix budget only once.
Its number of emitted complete addresses is bounded by the original
weighted partition function, including the zero-budget cases. -/
namespace Paper7.NativeDfsBudget.Masked
open Original Rectangle

theorem count (on_:Fin C→Bool) (n m:ℕ):
    (entries (weights on_ n) n m).length≤(entries (Rectangle.weights C n) n m).length:=by
  rw [←List.toFinset_card_of_nodup (no_repeats (weights on_ n) n m),←List.toFinset_card_of_nodup (no_repeats (Rectangle.weights C n) n m)]
  apply Finset.card_le_card
  intro xs h
  obtain ⟨x,rfl,_⟩:=(membership_ on_ xs n m).mp (List.mem_toFinset.mp h)
  exact x.property

theorem cost_bound (on_:Fin C→Bool) (n m:ℕ) (b:ℝ) (pos:0<b):
    (traffic (weights on_ n) n m:ℝ)≤((C*n+1)*(m+2):ℕ)*Real.exp (b*n+2*C/b):=by
  have fee:=measured (weights on_ n) n m
  rw [show (weights on_ n).length=C*n from List.length_ofFn] at fee
  have num:(entries (weights on_ n) n m).length≤(entries (Rectangle.weights C n) n m).length:=count on_ n m
  calc
    _≤((C*n+1)*(m+2):ℕ)*((entries (weights on_ n) n m).length:ℝ):=by exact_mod_cast fee
    _≤((C*n+1)*(m+2):ℕ)*((entries (Rectangle.weights C n) n m).length:ℝ):=by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _);exact_mod_cast num
    _≤_:=mul_le_mul_of_nonneg_left (Rectangle.count C n m b pos) (Nat.cast_nonneg _)

end Paper7.NativeDfsBudget.Masked
#print axioms Paper7.NativeDfsBudget.Masked.cost_bound
