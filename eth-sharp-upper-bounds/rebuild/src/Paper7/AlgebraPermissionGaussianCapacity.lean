import Paper7.AlgebraPermissionGaussianPhysicalCells

/-! All machine addresses and working word widths use integer
polynomial expressions in the public dimension and source height.
They dominate the sharper minor bound with its ceiling logarithm. -/
namespace Paper7.PermissionGaussianCapacity
open PermissionGaussianRun PermissionGaussianMinors PermissionGaussianWidth PermissionGaussianPhysicalCells

def work (N b:ℕ):=N*(b+N)
def precision (N b:ℕ):=bits (work N b)

theorem majorizes (N b:ℕ):width N b≤work N b:=by
  apply Nat.mul_le_mul_left;apply Nat.add_le_add_left
  exact (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr Nat.lt_two_pow_self.le

theorem mono (h:W≤W') (n:ℕ) (V:Table n) (d:ℤ) (safe_:Safe W n V d):Safe W' n V d:=by
  have weak:(2:ℤ)^W≤2^W':=pow_le_pow_right₀ (by norm_num) h
  have cross:(2:ℤ)^(2*W+1)≤2^(2*W'+1):=pow_le_pow_right₀ (by norm_num) (by omega)
  induction n generalizing d with
  | zero=>exact ⟨safe_.1.trans weak,fun i j=>(safe_.2 i j).trans weak⟩
  | succ n ih=>
    refine ⟨safe_.1.trans weak,fun i j=>(safe_.2.1 i j).trans weak,?_⟩
    intro r pick;obtain ⟨valid,nxt⟩:=safe_.2.2 r pick
    exact ⟨fun i j=>⟨(valid i j).1,(valid i j).2.trans cross⟩,ih _ _ nxt⟩

theorem original (Z:ZSquare N) (bound:Height Z b):Safe (work N b) N (pack Z) 1:=
  mono (majorizes N b) _ _ _ (PermissionGaussianWidth.original bound)

#print axioms majorizes
#print axioms original
end Paper7.PermissionGaussianCapacity
