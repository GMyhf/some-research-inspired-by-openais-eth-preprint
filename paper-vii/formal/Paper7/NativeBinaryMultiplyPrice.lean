import Paper7.NativeBinaryMultiply

namespace Paper7.NativeBinary

theorem mul_length (w k a b d s : ℕ) : (mulRows w k a b d s).length=w+k*(2+11*w) := by
  induction k generalizing a b with
  | zero=>simp only [mulRows,zeroRows,map_length,Nat.zero_mul,Nat.add_zero]
  | succ k ih=>
    rw [mulRows,List.length_append,List.length_append,List.length_append]
    rw [ih a (b+1),add_length,add_length]
    rw [maskRows,map_length]
    ring

#print axioms mul_length
end Paper7.NativeBinary
