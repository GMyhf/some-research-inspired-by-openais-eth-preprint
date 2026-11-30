import Paper7.NativeCauchyNormalizedMode
import Paper7.NativeOriginalPublicFiles
import Paper7.NativePublicGeometry

/-! An original tile's row slot and tile number determine its anchor
and normalized stride inside the actual full-coordinate machine. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial
  NativePackets NativeTiles FiniteTiles Polynomial
open scoped Polynomial

def tileAllT (w ell n half t row tile period count:Term k):Family k:=
  let e:=n.plus (.constant 1)
  .seq (NativeJetBinaryPower.prepareT w ell n (.constant 0))
    (normalizedMode w ell e (half.times (.constant 2)) half t ((half.plus tile).minus row) period count
      (.constant 0) (NativeJetBinaryPower.tableT w ell e (.constant 0))
      (NativeJetBinaryPower.zeroT w ell e (.constant 0)))
@[irreducible] def tileFamily:Family 9:=tileAllT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)

theorem tile_source_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups) (small:d<a)
    (t:Word (a+1)) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (r:Fin (2^(d+1)))
    (count:ℕ) (cross:¬(2:ℤ)^(d+1)∣gap t (anchor L small p g i r)) (z:AlgebraWord f w ell):
    let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
    let v:Fin 9→ℕ:=![w,ell,n,2^a,t.val,(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val,r.val,2^(d+1),count]
    rep f hm degree (rows 0 (NativeBinary.memory xs) (tileFamily.rows v))
      (resultBase w ell n) (coefAt L small t z p g i r count):=by
  let v:Fin 9→ℕ:=![w,ell,n,2^a,t.val,(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val,r.val,2^(d+1),count]
  let wt:Term 9:=.var 0;let lt:Term 9:=.var 1;let nt:Term 9:=.var 2
  let ht:Term 9:=.var 3;let row:Term 9:=.var 5;let tile:Term 9:=.var 6
  let e:Term 9:=nt.plus (.constant 1)
  let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
  let mid:=rows 0 (NativeBinary.memory xs) (NativeJetBinaryPower.prepare w ell n 0)
  have ready:=NativeJetBinaryPower.prepared f hm degree z []
  have table_eval:(NativeJetBinaryPower.tableT wt lt e (.constant 0)).eval v=
      NativeJetBinaryPower.tableBase w ell (n+1) 0:=by
    simp only [NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,e,Term.plus,Term.times_value,Term.eval,Bin.eval]
    rfl
  have zero_eval:(NativeJetBinaryPower.zeroT wt lt e (.constant 0)).eval v=
      NativeJetBinaryPower.zeroBase w ell (n+1) 0:=by
    simp only [NativeJetBinaryPower.zeroT,NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,e,
      Term.plus,Term.times_value,Term.eval,Bin.eval]
    rfl
  obtain ⟨s,_,stride,different⟩:=stride_normalization t (anchor L small p g i r) d cross
  have grid:(ht.times (.constant 2)).eval v=2^(a+1):=by
    rw [Term.times_value];change 2^a*2=2^(a+1);exact (pow_succ 2 a).symm
  have center:ht.eval v=(origin a).val:=(NativePublicGeometry.origin_value a).symm
  have excluded:((ht.plus tile).minus row).eval v=(anchor L small p g i r).val:=
    (NativePublicGeometry.anchor_value L small p g i r).symm
  have computed:=normalized_value wt lt e (ht.times (.constant 2)) ht (.var 4)
    ((ht.plus tile).minus row) (.var 7) (.var 8) (.constant 0)
    (NativeJetBinaryPower.tableT wt lt e (.constant 0)) (NativeJetBinaryPower.zeroT wt lt e (.constant 0))
    v f hm degree rfl (origin a) t (anchor L small p g i r) different grid center rfl excluded
    ⟨s,stride.symm⟩ mid z
    (by
      rw [zero_eval]
      change 0+NativeJetStore.size w ell (n+1)≤NativeJetBinaryPower.zeroBase w ell (n+1) 0+1
      simp only [NativeJetStore.size,NativeJetBinaryPower.zeroBase,NativeJetBinaryPower.tableBase,NativeJetBinaryPower.size]
      omega)
    (by
      rw [table_eval,zero_eval]
      change NativeJetBinaryPower.tableBase w ell (n+1) 0+w*((n+1)*(n+1)*(n+1))≤
        NativeJetBinaryPower.zeroBase w ell (n+1) 0+1
      unfold NativeJetBinaryPower.zeroBase;omega)
    ready.2.1 (by rw [table_eval];exact ready.2.2.2)
  dsimp only at computed
  rw [zero_eval] at computed
  dsimp only;rw [tileFamily]
  simp only [tileAllT,Family.rows,NativeJetBinaryPower.prepare_rows,rows_append]
  exact computed.2

#print axioms tile_source_output
end Paper7.NativeCauchyMachine
