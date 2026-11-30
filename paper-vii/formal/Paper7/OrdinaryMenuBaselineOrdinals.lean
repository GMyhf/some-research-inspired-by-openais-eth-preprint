import Paper7.OrdinaryMenuWholeWire

/-! Mixed-radix indices of the actual source ports before and after the
baseline fresh-unit list. These names are independent of all old signs. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
open SourceSeats SourceFormula SourceFilling SourceHost CNFCloning
open scoped Classical
theorem baseOriginal (p:Formula) (x:Position p.F) (b:Bool):
    ((baselineNames p).name.symm (.inl (x,b))).val=b.toNat+2*((places p).name.symm x).val:=
  (Order.inLeft ((places p).prod Order.bool) ((fill p).added.prod Order.bool) (x,b)).trans
    (Order.prodBit (places p) x b)
theorem baseAdded (p:Formula) (x:SourceFilling.New (fill p).L (fill p).H) (b:Bool):
    ((baselineNames p).name.symm (.inr (x,b))).val=M0 p+(b.toNat+2*((fill p).added.name.symm x).val):=
  (Order.inRight ((places p).prod Order.bool) ((fill p).added.prod Order.bool) (x,b)).trans
    (congrArg (M0 p+·) (Order.prodBit (fill p).added x b))
theorem oldDecode (p:Formula) (x:Position p.F) (b:Bool) (fit:b.toNat+2*((places p).name.symm x).val<M0 p):
    wire p ⟨b.toNat+2*((places p).name.symm x).val,fit⟩=(x,b):=by
  apply (wire p).symm.injective
  rw [(wire p).symm_apply_apply]
  exact Fin.ext (Order.prodBit (places p) x b).symm
theorem twoRows {n m:ℕ} (j:Fin n⊕Fin m):((Order.fin n).sum (Order.fin m)).name.symm j=finSumFinEquiv j:=by
  cases j <;>rfl
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.baseOriginal
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.baseAdded
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.oldDecode
