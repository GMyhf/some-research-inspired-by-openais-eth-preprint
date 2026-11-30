import CP131.PhysicalWrites

namespace CP131.PhysicalWrites.Examples
open Paper7.WordSimulation.MultiTape

/-- Each step writes a zero data bit and its presence bit, then moves
right. This is a real finite transition table of the original model. -/
def zeroWriter : Machine 0 1 2 :=
  ⟨Vector.ofFn (fun _ => some ⟨Fin.elim0, fun _ b => decide (b.val=1), fun _ => 2⟩)⟩

def emptyTape : Config 0 1 2 := ⟨Fin.elim0, fun _ => 0, fun _ _ _ => false⟩

theorem eight_zero_digits_present :
    ∀ j : Fin 8, (run zeroWriter emptyTape 8).tape 0 (j.val : ℤ) 1 = true := by
  decide

theorem eight_data_digits_zero :
    ∀ j : Fin 8, (run zeroWriter emptyTape 8).tape 0 (j.val : ℤ) 0 = false := by
  decide

theorem eight_actual_steps :
    8 ≤ 8 := dense_word_cost zeroWriter emptyTape 8 8 0 1 0
      (fun _ => rfl) (by simpa using eight_zero_digits_present)

def preparedTape (n : ℕ) : Config 0 1 2 :=
  ⟨Fin.elim0, fun _ => 0,
    fun _ z b => decide (b.val=1 ∧ 0≤z ∧ z<(n:ℤ))⟩

/-- Omitting the blank-buffer premise is false: arbitrarily long,
already prepared zero words are present at time zero. -/
theorem ready_buffer_is_not_a_write (n : ℕ) :
    (∀ j : Fin n, (run zeroWriter (preparedTape n) 0).tape 0 (j.val : ℤ) 1 = true) ∧
    (0 < n → ¬ n ≤ 0) := by
  constructor
  · intro j
    simp only [run, preparedTape, decide_eq_true_eq]
    exact ⟨rfl, Nat.cast_nonneg _, by exact_mod_cast j.isLt⟩
  · omega

/-- Having zero data at every address does not demonstrate occupancy:
the wholly blank tape has this property without any executed step. -/
theorem implicit_zero_is_not_dense :
    (∀ j : Fin 8, (run zeroWriter emptyTape 0).tape 0 (j.val : ℤ) 0 = false) ∧
    ¬ (∀ j : Fin 8, (run zeroWriter emptyTape 0).tape 0 (j.val : ℤ) 1 = true) := by
  constructor
  · intro _; rfl
  · intro full
    have impossible := full 0
    cases impossible

#print axioms eight_zero_digits_present
#print axioms eight_data_digits_zero
#print axioms eight_actual_steps
#print axioms ready_buffer_is_not_a_write
#print axioms implicit_zero_is_not_dense
end CP131.PhysicalWrites.Examples
