import Paper7.NativePacketWeightSource

/-! The packet caller runs the complete original row loop in generated
windows; no row action or product is passed to the machine as input. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial BigOperators

theorem rows_called (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T) (p:Fin B) (g:Fin groups)
    (order:Fin N≃Cols L p g) (x:PBits L p g) (pick:Fin (L.rows p g)→Option (Target s p g d K))
    (z:AlgebraWord f w ell) (H groupWidth choiceWidth:ℕ) (m:ℤ→Bool) (initial:AlgebraWord f w ell)
    (choiceBound:2^(d+1)*K+1≤2^(choiceWidth+1))
    (choices:∀i:Fin (L.rows p g),view m
      (choicesT.eval (parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val)+(choiceWidth+1)*i.val)
      (choiceWidth+1)=(BitStream.low (choiceWidth+1) (NativeChosenRow.choiceCode (pick i)) []).reverse)
    (rowFields:∀i:Fin (L.rows p g),view m
      (rowsT.eval (parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val)+(a+1)*i.val)
      (a+1)=(BitStream.low (a+1) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse)
    (columnFields:view m 0 (N*(a+1)+N)=
      NativeMoment.indexFile (a+1) N (NativeMoment.natFile (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val))++
      NativeMoment.flagFile N (NativeMoment.boolFile (fun j=>x.2 (order j))))
    (payload:view m
      (payloadT.eval (parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val))
      (w*(ell*(n+1)+(n+1)))=PermissionJetInverseSource.file ell (array f hm degree z)
        (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
    (flags:∀i:Fin (L.rows p g),m
      (flagsT.eval (parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val)+i.val:ℕ)=x.1 i)
    (coefficients:view m
      (coefficientsT.eval (parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val))
      ((n+1)*w)=NativeMoment.coefficientFile (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
    (current:rep f hm degree m
      (accumulatorT.eval (parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val)) initial):
    let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
    let out:=rows 0 m (rowProduct.rows v)
    (∀j:ℕ,j<accumulatorT.eval v → out j=m j) ∧ rep f hm degree out (accumulatorT.eval v)
      (initial*∏i:Fin (L.rows p g),ModeChoices.action
        (if x.1 i then localVal L s T z p g i x.2 else 1-localVal L s T z p g i x.2)
        (fun u=>if x.1 i then targetCoeff L s small T z p g i u else -targetCoeff L s small T z p g i u) (pick i)):=by
  let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
  obtain ⟨sr,cr,rr,fr,ia,ar,tr,_,lr,tir,pr⟩:=rooms v
  have coefficientsFit:coefficientsT.eval v+(n+1)*w≤accumulatorT.eval v:=by
    have h:=coefficient_end v
    change coefficientsT.eval v+(n+1)*w=sourceT.eval v at h
    omega
  have columnsFit:0+(N*(a+1)+N)≤accumulatorT.eval v:=by
    have h:=column_end v
    change N*(a+1)+N≤sourceT.eval v at h
    omega
  have payloadFit:payloadT.eval v+w*(ell*(n+1)+(n+1))≤accumulatorT.eval v:=by
    have h:=input_value v
    change inputT.eval v=payloadT.eval v+w*(ell*(n+1)+(n+1)) at h
    omega
  have ran:=NativeChosenRows.product_value f hm degree L s printed small T active p g order x.2 x.1 pick z
    choiceWidth (choicesT.eval v) (rowsT.eval v) 0 (payloadT.eval v) (flagsT.eval v) (coefficientsT.eval v)
    (accumulatorT.eval v) (temporaryT.eval v) (bufferT.eval v) (baseT.eval v) m initial
    (cr.trans ia.le) (rr.trans ia.le) columnsFit payloadFit (fr.trans ia.le) coefficientsFit
    ar tr lr tir pr choiceBound choices rowFields columnFields payload flags coefficients current
  dsimp only
  rw [rowProduct,NativeFamilyCompose.zero_rows,row_values]
  exact ran

#print axioms rows_called
end Paper7.NativePacketWeight
