import Paper7.NativeTileCoefficientFile
import Paper7.NativeOriginalMatrixCall
import Paper7.NativeFieldChoiceFile

/-! The actual original row field selects a tile-coefficient program.
The callee reads only the original argument and monic coefficients,
generates its own finite workspace, and writes the entire result back. -/
namespace Paper7.NativeOriginalTile
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles NativeCauchyMachine
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def sourceLengthT (w ell n a:Term k):Term k:=(a.plus (.constant 1)).plus (NativeOriginalMatrix.payloadT w ell n)
def destination (w ell n a:ℕ):ℕ:=(a+1)+w*(ell*(n+1)+(n+1))
def baseT (w ell n a:Term k):Term k:=(sourceLengthT w ell n a).plus (NativeJetStore.sizeT w ell (n.plus (.constant 1)))
def resultT (w ell n:Term k):Term k:=
  ((NativeJetBinaryPower.zeroT w ell (n.plus (.constant 1)) (.constant 0)).plus
    ((Term.constant 2).times (NativeJetStore.sizeT w ell (n.plus (.constant 1))))).plus (.constant 1)
def parameters:Fin 9→Term 10:=![.var 0,.var 1,.var 2,.var 4,.var 5,.var 9,.var 6,.var 7,.var 8]
@[irreducible] def body:Family 10:=
  NativeFamilyJetCall.code tileFamily parameters (.var 0) (.var 1) (.var 2)
    (NativeOriginalMatrix.payloadT (.var 0) (.var 1) (.var 2)) ((Term.var 3).plus (.constant 1))
    (baseT (.var 0) (.var 1) (.var 2) (.var 3)) (resultT (.var 0) (.var 1) (.var 2))
    (sourceLengthT (.var 0) (.var 1) (.var 2) (.var 3))
@[irreducible] def family:Family 9:=
  NativeFieldChoice.code body (.var 3) (.var 4) (.constant 0) (baseT (.var 0) (.var 1) (.var 2) (.var 3))

theorem source_length (w ell n a:Term k) (v:Fin k→ℕ):
    (sourceLengthT w ell n a).eval v=destination (w.eval v) (ell.eval v) (n.eval v) (a.eval v):=by
  simp only [sourceLengthT,Term.plus,Term.eval,Bin.eval,NativeOriginalMatrix.payload_value,destination]
theorem base_value (w ell n a:Term k) (v:Fin k→ℕ):
    (baseT w ell n a).eval v=destination (w.eval v) (ell.eval v) (n.eval v) (a.eval v)+
      NativeJetStore.size (w.eval v) (ell.eval v) (n.eval v+1):=by
  simp only [baseT,Term.plus,Term.eval,Bin.eval,source_length,NativeJetStore.sizeT,Term.times_value]
  rfl
theorem result_value (w ell n:Term k) (v:Fin k→ℕ):
    (resultT w ell n).eval v=resultBase (w.eval v) (ell.eval v) (n.eval v):=by
  simp only [resultT,NativeJetBinaryPower.zeroT,NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,
    NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,
    resultBase,NativeJetBinaryPower.zeroBase,NativeJetBinaryPower.tableBase,NativeJetBinaryPower.size,NativeJetStore.size]

theorem source_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups) (small:d<a)
    (t:Word (a+1)) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (r:Fin (2^(d+1)))
    (count:ℕ) (cross:¬(2:ℤ)^(d+1)∣gap t (anchor L small p g i r)) (z:AlgebraWord f w ell):
    let xs:=(BitStream.low (a+1) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse++
      PermissionJetInverseSource.file ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
    rep f hm degree (rows 0 (NativeBinary.memory xs)
      (family.rows ![w,ell,n,a,2^a,t.val,r.val,2^(d+1),count])) (destination w ell n a)
      (coefAt L small t z p g i r count):=by
  let row:ℕ:=(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val
  let bs:=(BitStream.low (a+1) row []).reverse
  let payload:=PermissionJetInverseSource.file ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  let xs:=bs++payload
  let m:=NativeBinary.memory xs
  let v:Fin 9→ℕ:=![w,ell,n,a,2^a,t.val,r.val,2^(d+1),count]
  let full:=extend v row
  have bl:bs.length=a+1:=by simp only [bs,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have pl:payload.length=w*(ell*(n+1)+(n+1)):=
    (PermissionJetInverseSource.raw ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)).1
  have parsed:=view_split m 0 bs payload (memory_view xs)
  have rowField:view m 0 (a+1)=bs:=by simpa only [bl] using parsed.1
  have payloadField:view m (a+1) (w*(ell*(n+1)+(n+1)))=payload:=by
    simpa only [Nat.zero_add,bl,pl] using parsed.2
  have args:Family.Window.args parameters full=![w,ell,n,2^a,t.val,row,r.val,2^(d+1),count]:=by
    funext j;fin_cases j <;> rfl
  have canonical:rep f hm degree (rows 0 (NativeBinary.memory payload) (tileFamily.rows (Family.Window.args parameters full)))
      ((resultT (.var 0) (.var 1) (.var 2)).eval full) (coefAt L small t z p g i r count):=by
    rw [args,result_value]
    exact tile_source_output f hm degree L small t p g i r count cross z
  have computed:=NativeFamilyJetCall.value tileFamily parameters (.var 0) (.var 1) (.var 2)
    (NativeOriginalMatrix.payloadT (.var 0) (.var 1) (.var 2)) ((Term.var 3).plus (.constant 1))
    (baseT (.var 0) (.var 1) (.var 2) (.var 3)) (resultT (.var 0) (.var 1) (.var 2))
    (sourceLengthT (.var 0) (.var 1) (.var 2) (.var 3)) full f hm degree rfl m payload
    (coefAt L small t z p g i r count)
    (by rw [NativeOriginalMatrix.payload_value];exact pl.symm)
    (by rw [NativeOriginalMatrix.payload_value,base_value];change (a+1)+w*(ell*(n+1)+(n+1))≤destination w ell n a+_;unfold destination;omega)
    (by simpa only [NativeOriginalMatrix.payload_value,Term.plus,Term.eval,Bin.eval] using payloadField)
    (by rw [source_length,base_value];exact le_rfl) canonical
  have bodyResult:rep f hm degree (rows 0 m (body.rows full)) (destination w ell n a)
      (coefAt L small t z p g i r count):=by
    rw [body]
    simpa only [source_length] using computed.2
  have chosen:=NativeFieldChoice.value body (.var 3) (.var 4) (.constant 0)
    (baseT (.var 0) (.var 1) (.var 2) (.var 3)) v row m
    (by change 2^a≤2^(a+1);exact Nat.pow_le_pow_right (by decide) (by omega)) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).isLt rowField
  have bounded:=NativeFieldChoice.live_bound body (.var 4)
    (baseT (.var 0) (.var 1) (.var 2) (.var 3)) v
  rw [base_value] at bounded
  change destination w ell n a+NativeJetStore.size w ell (n+1)<_ at bounded
  dsimp only
  rw [family]
  intro q j hq hj
  apply Eq.trans ?_ (bodyResult q j hq hj)
  apply view_congr
  intro b hb
  have span:=after w (destination w ell n a) _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hq hj)
  change destination w ell n a+w*(q*(n+1)+j)+w≤destination w ell n a+NativeJetStore.size w ell (n+1) at span
  exact chosen _ (by unfold slot;omega)

#print axioms source_output
end Paper7.NativeOriginalTile
