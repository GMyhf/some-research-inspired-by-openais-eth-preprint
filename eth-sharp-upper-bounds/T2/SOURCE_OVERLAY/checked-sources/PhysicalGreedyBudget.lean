import PhysicalGreedyLoop

namespace ETHSharpOuter.PhysicalGreedy
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange
open Paper7.NativeDfsControl.Exchange.Controller

def visitsCost (T : ℕ→ℕ) (n : ℕ) : ℕ := ((List.range n).map T).sum

theorem one_charged_callback_per_stage (states : ℕ→Word) (P T : ℕ→ℕ) (n : ℕ) :
    spent states (fun j=>P j+T j) n = spent states P n + 28*visitsCost T n := by
  induction n with
  | zero => simp [spent,visitsCost]
  | succ n ih =>
    simp only [spent,visitsCost,List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at *
    rw [ih]
    unfold fee callPrice
    omega

theorem compact_controller_space (states : ℕ→Word) (W : ℕ→ℕ) (n B S : ℕ)
    (len : ∀ j ≤ n, (states j).length ≤ B) (callback_ : ∀ j<n, W j≤S) :
    spaceAt states W n ≤ 32*(B+1) + 16*(S+1) := by
  induction n with
  | zero => simp [spaceAt]
  | succ n ih =>
    simp only [spaceAt,List.range_succ,List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil]
    apply max_le (ih (fun j hj=>len j (by omega)) (fun j hj=>callback_ j (by omega)))
    unfold room
    rw [show (false::states n).length = (states n).length+1 from rfl]
    rw [show (true::states (n+1)).length = (states (n+1)).length+1 from rfl]
    have l := len n (by omega)
    have r := len (n+1) le_rfl
    have s := callback_ n (by omega)
    apply max_le
    · omega
    · unfold sweepTime width
      rw [source_length,source_length]
      omega

#print axioms one_charged_callback_per_stage
#print axioms compact_controller_space
end ETHSharpOuter.PhysicalGreedy
