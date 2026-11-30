import Paper7.NativeBarrierStar

namespace Paper7.NativeBarrier
open NativeNetwork NativePackets Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I J R:Type} [Fintype I] [Fintype J] [CommRing R]
variable (T:(I→Bool)→R) (row:I⊕J→Bool→R) (pin:J→Bool)
variable {a B:ℕ} (F:Packing (star T row pin) a B)

noncomputable def argument (K:MatrixEntry F.P R) (x:I⊕J→Bool) (e:I⊕J):R:=
  let z:=F.rowWire.symm e
  form F.P K z.1 (colEquiv F x z.1) z.2

theorem row_file (y:Y F.P):
    leftValue F y=∏p,∏i,row (F.rowWire ⟨p,i⟩) (y p i):=by
  change (∏e:I⊕J,row e (rowBits F y e))=_
  calc
    _=∏z:Row F.P,row (F.rowWire z) (rowBits F y (F.rowWire z)):=by
      symm;apply Fintype.prod_equiv F.rowWire;intro z;rfl
    _=_:=by
      rw [Fintype.prod_sigma]
      apply prod_congr rfl
      intro p _
      apply prod_congr rfl
      intro i _
      have actual:rowBits F y (F.rowWire ⟨p,i⟩)=y p i:=by
        unfold rowBits;rw [Equiv.symm_apply_apply]
      rw [actual]

theorem all_deformed (K:MatrixEntry F.P R):
    deformation F.P (leftValue F) (rightValue F) K=
      ∑x:I⊕J→Bool,(∏w,(star T row pin).rval w x)*
        ∏e,blend (row e) (argument T row pin F K x e):=by
  have left:leftValue F=(fun y=>∏p,∏i,row (F.rowWire ⟨p,i⟩) (y p i)):=funext (row_file T row pin F)
  rw [left,unary_deformation,←(colEquiv F).sum_comp]
  apply sum_congr
  · ext x;simp
  · intro x _
    have column:rightValue F (colEquiv F x)=∏w,(star T row pin).rval w x:=by
      unfold rightValue
      have read:colBits F (colEquiv F x)=x:=(colEquiv F).left_inv x
      rw [read]
    rw [column]
    congr 1
    calc
      _=∏z:Row F.P,blend (row (F.rowWire z)) (argument T row pin F K x (F.rowWire z)):=by
        rw [Fintype.prod_sigma]
        apply prod_congr rfl
        intro p _
        apply prod_congr rfl
        intro i _
        unfold argument
        rw [F.rowWire.symm_apply_apply]
      _=_:=by apply Fintype.prod_equiv F.rowWire;intro z;rfl

theorem star_deformed (K:MatrixEntry F.P R):
    deformation F.P (leftValue F) (rightValue F) K=
      ∑x:I→Bool,T x*∏e,blend (row e) (argument T row pin F K (filled pin x) e):=by
  rw [all_deformed,collapse]

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.star_deformed
