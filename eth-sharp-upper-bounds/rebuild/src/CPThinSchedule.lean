import SharpSchedule
import ThinSparseParameter

namespace ETHSharpOuter
open Paper7.MainSparse ETHSharpOuter.ThinSparse

def sourceScale (n : ℕ) : ℕ := Nat.clog 2 n
def sourceParameter (k n : ℕ) : ℕ := parameter k (dyadicIndex (sourceScale n))

theorem source_parameter_bound (k n : ℕ) :
    sourceParameter k n ≤ 2^(safetyExponent k+2)*(sourceScale n+1)^2 := by
  have step := dyadic_parameter_scale (sourceScale n) (2^(safetyExponent k+1)) (sourceParameter k n)
    (parameter_scale k (dyadicIndex (sourceScale n)))
  rw [show safetyExponent k + 2 = (safetyExponent k + 1)+1 by omega, pow_succ]
  simpa only [Nat.mul_comm 2 (2^(safetyExponent k+1))] using step

theorem tree_sharp_count {V : Type} [Fintype V] [DecidableEq V] (F : Form V) (k : ℕ)
    (k2 : 2 ≤ k) (w : widthAtMost F k) :
    let n := Fintype.card V
    let M := sourceParameter k n
    (sparsify F k M).nodes ≤
      4*(depthConstant k M*n+1)*2^(n / quota (sourceScale n)) := by
  dsimp only
  have h := dyadic_tree F k (dyadicIndex (sourceScale (Fintype.card V))) k2 w
  apply h.trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (sharp_integer_exponent (Fintype.card V) (sourceScale (Fintype.card V))))

theorem tree_terminal_occurrence {V : Type} [Fintype V] [DecidableEq V]
    (F G : Form V) (k : ℕ) (hk : 0 < k) (w : widthAtMost F k)
    (hG : G ∈ (sparsify F k (sourceParameter k (Fintype.card V))).leaves) (v : V) :
    occurrence G (v, false) + occurrence G (v, true) ≤
      4*(2^(safetyExponent k+2)*(sourceScale (Fintype.card V)+1)^2)^(k-1) := by
  have hM := (parameter_test k (dyadicIndex (sourceScale (Fintype.card V)))).1
  apply (sparsify_leaf F k _ hM hk w G hG v).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (source_parameter_bound k (Fintype.card V)) _)

theorem tree_preserves_count {V : Type} [Fintype V] [DecidableEq V] (F : Form V) (k : ℕ) (w : (V → Bool) → ℕ) :
    ((sparsify F k (sourceParameter k (Fintype.card V))).leaves.map (fun G => weight G w)).sum =
      weight F w :=
  sparsify_value F k _ w

theorem source_depth_bound (k n : ℕ) :
    depthConstant k (sourceParameter k n) ≤
      (4*k*(3*2^(safetyExponent k+2))^k) * (sourceScale n+1)^(2*k) := by
  let M := sourceParameter k n
  let B := 2^(safetyExponent k+2)
  let L := sourceScale n+1
  have m : 2 ≤ M := (parameter_test k (dyadicIndex (sourceScale n))).1
  have cap : M ≤ B*L^2 := source_parameter_bound k n
  have h (i : ℕ) (hi : i ∈ Finset.range (k-1)) :
      (3*M)^i ≤ (3*B*L^2)^k := by
    have ik : i ≤ k := (Nat.le_of_lt (Finset.mem_range.mp hi)).trans (Nat.sub_le k 1)
    apply (Nat.pow_le_pow_right (by omega : 0 < 3*M) ik).trans
    have t := Nat.mul_le_mul_left 3 cap
    rw [mul_assoc 3 B] at ⊢
    exact Nat.pow_le_pow_left t _
  unfold depthConstant
  calc
    _ ≤ 4 * ∑ _i ∈ Finset.range (k-1), (3*B*L^2)^k :=
      Nat.mul_le_mul_left 4 (Finset.sum_le_sum h)
    _ ≤ 4 * (k*(3*B*L^2)^k) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.sub_le k 1))
    _ = _ := by rw [mul_pow (3*B), ← pow_mul]; ring

theorem tree_sharp_depth {V : Type} [Fintype V] [DecidableEq V] (F : Form V) (k : ℕ)
    (w : widthAtMost F k) (path : List Bool)
    (hp : path ∈ (sparsify F k (sourceParameter k (Fintype.card V))).paths) :
    path.length ≤
      (4*k*(3*2^(safetyExponent k+2))^k)*(sourceScale (Fintype.card V)+1)^(2*k)*Fintype.card V := by
  have hM := (parameter_test k (dyadicIndex (sourceScale (Fintype.card V)))).1
  exact (sparsify_path F k _ hM w path hp).1.trans
    (Nat.mul_le_mul_right _ (source_depth_bound k (Fintype.card V)))

#print axioms source_depth_bound
#print axioms tree_sharp_depth
#print axioms source_parameter_bound
#print axioms tree_sharp_count
#print axioms tree_terminal_occurrence
#print axioms tree_preserves_count

end ETHSharpOuter


