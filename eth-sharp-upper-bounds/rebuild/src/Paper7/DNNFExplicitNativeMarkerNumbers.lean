import Paper7.DNNFExplicitNativeMarkerNames
import Paper7.FinitePrecisionOrdinaryMenu

/-! The marker index uses three binary slot words and a genuine
coordinate-wise packet name. The two copy halves split numerically
at their common midpoint. -/
namespace Paper7.DNNF.Explicit.NativeMarker
open MarkerHost MarkerBatch SourceSeats
variable {a K:ℕ}

def vectorNum (a:ℕ):Vec a≃Fin (2^a):=finFunctionFinEquiv
theorem decoded (x:Fin (2^a)):(vectorNum a).symm x=encode x:=by
  funext i
  change (⟨x.val/2^i.val%2,_⟩:Fin 2)=(if x.val.testBit i.val then (1:Bit) else 0)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h:=Nat.mod_lt (x.val/2^i.val) (by decide:0<2)
  split
  · apply Fin.ext;change _=1;rename_i b;exact of_decide_eq_true b
  · apply Fin.ext;change x.val/2^i.val%2=0;rename_i b
    have ne:x.val/2^i.val%2≠1:=by simpa using b
    omega

def batchSize (a:ℕ):=((2^a)*2)*(2^a)
def batchNum (a:ℕ):Batch a≃Fin (batchSize a):=
  ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (((vectorNum a).prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv) (vectorNum a)).trans finProdFinEquiv))

theorem splitSize (a h:ℕ) (ha:0<a):
    (2*OrdinaryMenu.baselineQuarter a h)*4=OrdinaryMenu.baselineQuarter a h*4+h*batchSize a:=by
  have e:Fintype.card (Batch a)=batchSize a:=(Fintype.card_congr (batchNum a)).trans (Fintype.card_fin _)
  rw [←e,←OrdinaryMenu.marker_balance a h ha];ring

def split (a h:ℕ) (ha:0<a):Copies (2*OrdinaryMenu.baselineQuarter a h)≃Copies (OrdinaryMenu.baselineQuarter a h)⊕(Fin h×Batch a):=
  ((finProdFinEquiv.trans (finCongr (splitSize a h ha))).trans finSumFinEquiv.symm).trans
    (Equiv.sumCongr finProdFinEquiv.symm (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr (batchNum a).symm)))

end Paper7.DNNF.Explicit.NativeMarker
#print axioms Paper7.DNNF.Explicit.NativeMarker.split
