import Paper7.NormalBarrierD1Budget

/-! Finitely many actual phases share the same original D1 exponent.
Only its universal constant is increased. -/
noncomputable section
namespace Paper7.NormalBarrier.D1Budget
open NativeDfsActive

theorem add_left (J K s d : ℕ) : rounded J s d≤rounded (J+K) s d := by
  apply Nat.ceil_mono
  rw [←Rate.gain_add]
  exact le_mul_of_one_le_right (zero_le_one.trans (Rate.gain_one ..)) (Rate.gain_one ..)

theorem add_right (J K s d : ℕ) : rounded K s d≤rounded (J+K) s d := by
  rw [Nat.add_comm J K]
  exact add_left K J s d

end Paper7.NormalBarrier.D1Budget
#print axioms Paper7.NormalBarrier.D1Budget.add_left
