import Paper7.GlobalBridgeDiamondPrice

/-! The exhibited integral rank factorization is minimal over the
rationals. The invertible U block is extracted with two coordinate
projections, so no rectangular submatrix rank assumption is required. -/
noncomputable section
namespace Paper7.GlobalBridge.Diamonds
open Matrix
open scoped BigOperators Classical

theorem middle {A B C D R:Type} [Fintype A] [Fintype B] [Semiring R]
    (a:Matrix C A R) (b:Matrix C B R) (c:Matrix A D R) (d:Matrix B D R):
    join a b*stack c d=a*c+b*d:=by
  ext i j;rw [Matrix.mul_apply,Fintype.sum_sum_type];rfl

def first (r:ℕ):Matrix (V r) (Big r) ℚ:=join 1 0
def embed (r:ℕ):Matrix (Big r) (V r) ℚ:=stack 1 0
def left (r:ℕ):Matrix (Big r) (V r) ℚ:=stack (castMatrix (U r)) (castMatrix (unitRow (start r)))
def right (r:ℕ):Matrix (V r) (Big r) ℚ:=join 1 (castMatrix (col r))

theorem rational_factor (r:ℕ):left r*right r=castMatrix (completion r):=by
  rw [←factor,cast_product]
  have l:castMatrix (R:=ℚ) (stack (U r) (unitRow (start r)))=left r:=by ext i j;cases i <;>rfl
  have z:castMatrix (R:=ℚ) (join (1:Matrix (V r) (V r) ℤ) (col r))=right r:=by
    ext i j;cases j with
    | inl j=>change (((1:Matrix (V r) (V r) ℤ) i j:ℤ):ℚ)=(1:Matrix (V r) (V r) ℚ) i j
             by_cases h:i=j <;>simp [Matrix.one_apply,h]
    | inr j=>rfl
  rw [l,z]
theorem minor (r:ℕ):first r*castMatrix (completion r)*embed r=castMatrix (U r):=by
  rw [←rational_factor,←Matrix.mul_assoc,first,left,middle,Matrix.one_mul,Matrix.zero_mul,add_zero,
    Matrix.mul_assoc,right,embed,middle,Matrix.one_mul,Matrix.mul_zero,add_zero,Matrix.mul_one]

theorem rank_h (r:ℕ):(castMatrix (R:=ℚ) (completion r)).rank=3*r+1:=by
  rw [←count]
  apply le_antisymm
  · rw [←rational_factor];exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_card_width _)
  · have det:(castMatrix (R:=ℚ) (U r)).det=1:=by
      have eq:((U r).det:ℚ)=(castMatrix (R:=ℚ) (U r)).det:=(Int.castRingHom ℚ).map_det _
      rw [←eq,detU];norm_num
    have full:=Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (det ▸ isUnit_one))
    rw [←full,←minor]
    exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)
end Paper7.GlobalBridge.Diamonds
#print axioms Paper7.GlobalBridge.Diamonds.rank_h
