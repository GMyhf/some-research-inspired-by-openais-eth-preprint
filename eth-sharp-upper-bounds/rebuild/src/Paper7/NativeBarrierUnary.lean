import Paper7.AlgebraNativeNetwork

namespace Paper7.NativeBarrier
open NativePackets NativeNetwork Finset
open scoped BigOperators
variable {R:Type} [CommRing R] {a B:ℕ} (G:Layout a B)

def blend (r:Bool→R) (x:R):R:=r false+(r true-r false)*x

theorem unary_deformation (r:RowUnary G R) (C:Xbits G→R) (K:MatrixEntry G R):
    deformation G (fun y=>∏p,∏i,r p i (y p i)) C K=
      ∑x:Xbits G,C x*∏p,∏i,blend (r p i) (form G K p (x p) i):=by
  classical
  unfold deformation
  apply sum_congr rfl
  intro x _
  calc
    _=C x*∑y:Y G,∏p,∏i,r p i (y p i)*(if y p i then form G K p (x p) i else 1-form G K p (x p) i):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      simp only [prod_mul_distrib]
      ring
    _=C x*∏p,∑y:Fin (G.rows p)→Bool,∏i,r p i (y i)*(if y i then form G K p (x p) i else 1-form G K p (x p) i):=by
      rw [Fintype.prod_sum]
    _=_:=by
      congr 1
      apply prod_congr rfl
      intro p _
      exact NativeEscape.row_sum (r p) (form G K p (x p))

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.unary_deformation
