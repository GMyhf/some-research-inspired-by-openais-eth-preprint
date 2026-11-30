import Paper7.NativeSourceProductMachine
import Paper7.NativeOriginalGeometryUnpack

/-! The full physical program computes the original sourcePowers on
the original column set and original address, in every ring coordinate. -/
namespace Paper7.NativeOriginalSourceProduct
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeOriginalFilteredMoment
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial BigOperators

def denseNat {B groups d K:ℕ} {s:Symbols B groups} (β:Address s d K) (p:Fin B) (h r k:ℕ):ℕ:=
  if hg:h<groups then if hr:r<2^(d+1) then if hk:k<K then
    dense β p ⟨h,hg⟩ ⟨r,hr⟩ ⟨k,hk⟩ else 0 else 0 else 0

def columns {a B d groups N:ℕ} {G:Layout a B} (L:TileMap G d groups) (p:Fin B) (g:Fin groups)
    (order:Fin N≃Cols L p g):ℕ→ℕ:=
  NativeMoment.natFile (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val)

theorem product_original {R:Type} [CommRing R] {a B d groups K N:ℕ} {G:Layout a B}
    (L:TileMap G d groups) (s:Symbols B groups) (β:Address s d K) (p:Fin B) (g:Fin groups)
    (order:Fin N≃Cols L p g) (x:PBits L p g) (H:ℕ)
    (width:∀h r k,dense β p h r k<2^H):
    (∏h∈Finset.range groups,∏t∈Finset.range (2^(d+1)),∏k∈Finset.range K,
      if (if 2^d≤t then (s p true).val else (s p false).val)=g.val then
        (NativeMoment.moment R N k (indices L p g order)
          (fun j=>bits L p g order x.2 j && decide (tiles L p g order j=t)))^
            (denseNat β p h t k%2^H) else 1)=SelectedPacket.sourcePowers L s β p g x:=by
  rw [←NativeOriginalSourceFactors.product_eq]
  rw [←Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro h _
  rw [←Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro t _
  rw [←Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro k _
  have owner:(if 2^d≤t.val then (s p true).val else (s p false).val)=(src s p t).val:=by
    by_cases branch:2^d≤t.val
    · simp only [src,digit,Nat.mod_eq_of_lt t.isLt,branch,decide_true,if_true]
    · simp only [src,digit,Nat.mod_eq_of_lt t.isLt,branch,decide_false,if_false]
  simp only [denseNat,dif_pos h.isLt,dif_pos t.isLt,dif_pos k.isLt,
    Nat.mod_eq_of_lt (width h t k),owner]
  exact NativeOriginalSourceFactors.original_factor L s β p g h order t k x.2

theorem original_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (small:d<a) (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (H groupWidth:ℕ) (width:∀h r k,dense β p h r k<2^H)
    (groupFit:groups≤2^(groupWidth+1)):
    let v:Fin 13→ℕ:=![w,ell,n,a,d,N,K,H,2^(d+1),2^d,groupWidth,g.val,groups]
    let xs:=NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
      (columns L p g order) (bits L p g order x.2) (s p false).val (s p true).val (denseNat β p)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
    rep f hm degree (rows 0 (NativeBinary.memory xs) (NativeSourceProduct.machineFamily.rows v))
      (NativeSourceProduct.accumulator v) (SelectedPacket.sourcePowers L (R:=AlgebraWord f w ell) s β p g x):=by
  have indexBound:∀j,j<N → indices L p g order j<2^(a-d):=by
    intro j hj
    rw [indices,NativeMoment.natFile,dif_pos hj]
    exact NativeOriginalGeometryUnpack.index_small L small p g (order ⟨j,hj⟩).1 (order ⟨j,hj⟩).2
  have physical:∀j,j<N → columns L p g order j=tiles L p g order j+2^(d+1)*indices L p g order j:=by
    intro j hj
    simp only [columns,tiles,indices,NativeMoment.natFile,dif_pos hj]
    exact L.physical p g (order ⟨j,hj⟩).1 (order ⟨j,hj⟩).2
  have computed:=NativeSourceProduct.source_output f hm degree w ell a d N K H (2^(d+1)) (2^d)
    groupWidth g.val groups (columns L p g order) (indices L p g order) (tiles L p g order)
    (bits L p g order x.2) (s p false).val (s p true).val (denseNat β p) small
    (tile_bound L p g order) indexBound physical le_rfl
    ((s p false).isLt.trans_le groupFit) ((s p true).isLt.trans_le groupFit) (g.isLt.trans_le groupFit)
  dsimp only at computed ⊢
  rw [product_original L s β p g order x H width] at computed
  exact computed

#print axioms product_original
#print axioms original_output
end Paper7.NativeOriginalSourceProduct
