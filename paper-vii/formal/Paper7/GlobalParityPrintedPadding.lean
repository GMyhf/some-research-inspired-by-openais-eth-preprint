import Paper7.GlobalParityBinaryTower
import Paper7.AlgebraPrintedWidths

/-! Exact original real-logarithmic copy count at an effectively padded
host size, with less than a factor of two enlargement in N+2. -/
namespace Paper7.GlobalParityPrintedPadding
def q (d:ℕ):=Nat.clog 2 (d+2)
def size (d:ℕ):=2^q d-2
def extra (d:ℕ):=size d-d
theorem parameters (d:ℕ):d≤size d ∧ size d+2=2^q d ∧ size d+2<2*(d+2) ∧ d+extra d=size d:=by
  have b:=GlobalParityBinaryTower.widths (d+2) (by omega)
  rw [GlobalParityBinaryTower.dimension] at b
  change d+2≤2^q d ∧ 2^q d<2*(d+2) at b
  unfold size extra size;omega
theorem original (d:ℕ):PhysicalCells.printedK (size d)=(q d)^2:=by
  rw [PhysicalCells.printedK,(parameters d).2.1,Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  exact_mod_cast (Nat.ceil_natCast ((q d)^2))
#print axioms original
end Paper7.GlobalParityPrintedPadding
