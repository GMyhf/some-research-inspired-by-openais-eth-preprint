import Paper7.NativePacketWeightBounds

/-! The source-powers subcall is made on the physically copied original
prefix. Its complete result is copied back while the live row product survives. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeOriginalFilteredMoment
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def parameters (w ell n a d N K H groupWidth group groups M choiceWidth T:ℕ):Fin 17→ℕ:=
  ![w,ell,n,a,d,N,K,H,2^(d+1),2^d,groupWidth,group,groups,M,choiceWidth,T,2^a]

theorem powers_parameters (w ell n a d N K H groupWidth group groups M choiceWidth T:ℕ):
    powerValues (parameters w ell n a d N K H groupWidth group groups M choiceWidth T)=
      ![w,ell,n,a,d,N,K,H,2^(d+1),2^d,groupWidth,group,groups]:=by
  funext i;fin_cases i <;> rfl

theorem source_called (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (small:d<a) (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (H groupWidth choiceWidth T:ℕ) (width:∀h r k,dense β p h r k<2^H)
    (groupFit:groups≤2^(groupWidth+1)) (m:ℤ→Bool)
    (source:view m 0 (sourceT.eval (parameters w ell n a d N K H groupWidth g.val groups
      (L.rows p g) choiceWidth T))=
      NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
        (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
        (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
        (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)):
    let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T
    let out:=rows 0 m (sourceProduct.rows v)
    (∀j:ℕ,j<baseT.eval v → (j<temporaryT.eval v ∨ temporaryT.eval v+NativeJetStore.size w ell (n+1)≤j) → out j=m j) ∧
      rep f hm degree out (temporaryT.eval v)
        (SelectedPacket.sourcePowers L (R:=AlgebraWord f w ell) s β p g x):=by
  let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T
  let xs:=NativeSourceProduct.sourceFile a N groupWidth H K (2^(d+1)) groups
    (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
    (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  have len:sourceT.eval v=xs.length:=by
    rw [source_value]
    exact (NativeSourceProduct.raw a N groupWidth H K (2^(d+1)) groups
      (NativeOriginalSourceProduct.columns L p g order) (bits L p g order x.2)
      (s p false).val (s p true).val (NativeOriginalSourceProduct.denseNat β p)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)).1.symm
  have computed:rep f hm degree
      (rows 0 (NativeBinary.memory xs) (NativeSourceProduct.machineFamily.rows (Family.Window.args powerArgs v)))
      ((Family.Window.term powerArgs NativeSourceProduct.accumulatorT).eval v)
      (SelectedPacket.sourcePowers L (R:=AlgebraWord f w ell) s β p g x):=by
    rw [power_values,result_value]
    exact NativeOriginalSourceProduct.original_output f hm degree L s small β p g order x H groupWidth width groupFit
  have allRooms:=rooms v
  have bufferRoom:bufferT.eval v≤baseT.eval v:=by have h:=base_value v;omega
  have destination:temporaryT.eval v+NativeJetStore.size w ell (n+1)≤baseT.eval v:=
    allRooms.2.2.2.2.2.2.1.trans bufferRoom
  have computed_:=NativeFamilyJetCall.value NativeSourceProduct.machineFamily powerArgs
    (.var 0) (.var 1) (.var 2) sourceT (.constant 0) baseT
    (Family.Window.term powerArgs NativeSourceProduct.accumulatorT) temporaryT v f hm degree rfl m xs
    (SelectedPacket.sourcePowers L (R:=AlgebraWord f w ell) s β p g x)
    len (by simpa only [Term.eval,Nat.zero_add] using allRooms.2.2.2.2.2.2.2.1) source destination computed
  simpa only [sourceProduct] using computed_

#print axioms source_called
end Paper7.NativePacketWeight
