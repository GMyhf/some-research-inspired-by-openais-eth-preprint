import Paper7.DNNFExplicitNativeMarkerNumbers

/-! Public marker serials name whole signed components. The abstract
block integer is identified by its two actual packet words and its
batch number before entering the printed tuple. -/
namespace Paper7.DNNF.Explicit.NativeMarker
open MarkerHost MarkerBatch SourceSeats
variable {a h:ℕ}

def blockSize (a h:ℕ):=(64^a*64^a)*h
noncomputable def blockNum (a h:ℕ):Fin (MarkedSeats.blocks a 64 h)≃Fin (blockSize a h):=
  (MarkedSeats.key a 64 h).trans (((Equiv.prodCongr
    ((Equiv.prodComm _ _).trans ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv)) (Equiv.refl _))).trans finProdFinEquiv)

theorem block_value (z:Cell a 64) (g:Fin h):
    (blockNum a h ((MarkedSeats.key a 64 h).symm (z,g))).val=
      ((finFunctionFinEquiv z.2).val*(64^a)+(finFunctionFinEquiv z.1).val)*h+g.val:=by
  simp only [blockNum,Equiv.trans_apply,Equiv.apply_symm_apply]
  change g.val+h*((finFunctionFinEquiv z.1).val+(64^a)*(finFunctionFinEquiv z.2).val)=_;ring

def componentSize (a h:ℕ):=((blockSize a h*2^a)*2^a)*2^a
def tuple (t b x d:ℕ) (n:ℕ):=((t*n+b)*n+x)*n+d

noncomputable def componentNum (a h:ℕ):Units (MarkedSeats.blocks a 64 h) a≃Fin (componentSize a h):=
  unitKey.trans ((Equiv.prodAssoc _ _ _).symm.trans
    (((Equiv.prodCongr (((blockNum a h).prodCongr (Equiv.refl _)).trans finProdFinEquiv) (Equiv.refl _))).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((Equiv.prodCongr (((Equiv.refl _).prodCongr (vectorNum a)).trans finProdFinEquiv) (vectorNum a))).trans finProdFinEquiv))))

theorem component_value (key:Key (MarkedSeats.blocks a 64 h) a):
    (componentNum a h (unitKey.symm key)).val=tuple (blockNum a h key.1).val key.2.1.val
      (vectorNum a key.2.2.1).val (vectorNum a key.2.2.2).val (2^a):=by
  simp only [componentNum,Equiv.trans_apply,Equiv.apply_symm_apply]
  change (vectorNum a key.2.2.2).val+2^a*((vectorNum a key.2.2.1).val+2^a*(key.2.1.val+2^a*(blockNum a h key.1).val))=_
  unfold tuple;ring

end Paper7.DNNF.Explicit.NativeMarker
#print axioms Paper7.DNNF.Explicit.NativeMarker.component_value
