import Paper7.NativePacketWeightInputFrame

/-! The complete active branch computes the product of all original row
actions and all original source powers, on the actual source tape. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeOriginalFilteredMoment
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial PermissionCoordinateInput Polynomial
open scoped Polynomial BigOperators

noncomputable def rowWeight {R:Type} [CommRing R] {a B d groups K:ℕ} {G:Layout a B}
    (L:TileMap G d groups) (s:Symbols B groups) (small:d<a) (T:Word (a+1)) (z:R)
    (p:Fin B) (g:Fin groups) (x:PBits L p g) (pick:Fin (L.rows p g)→Option (Target s p g d K)):R:=
  ∏i:Fin (L.rows p g),ModeChoices.action
    (if x.1 i then localVal L s T z p g i x.2 else 1-localVal L s T z p g i x.2)
    (fun u=>if x.1 i then targetCoeff L s small T z p g i u else -targetCoeff L s small T z p g i u) (pick i)

theorem good_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (pick:Fin (L.rows p g)→Option (Target s p g d K)) (z:AlgebraWord f w ell)
    (H groupWidth choiceWidth:ℕ) (width:∀h r k,dense β p h r k<2^H)
    (groupFit:groups≤2^(groupWidth+1)) (choiceBound:2^(d+1)*K+1≤2^(choiceWidth+1)) (m:ℤ→Bool)
    (data:Input f hm degree L s β p g order x z H groupWidth choiceWidth T m
      (fun i=>NativeChosenRow.choiceCode (pick i))):
    let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
    let out:=rows 0 m (good.rows v)
    (∀j:ℕ,j < inputT.eval v → out j=m j) ∧ rep f hm degree out (accumulatorT.eval v)
      (rowWeight L s small T z p g x pick*SelectedPacket.sourcePowers L s β p g x):=by
  let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
  let m1:=rows 0 m (unit.rows v)
  let m2:=rows 0 m1 (rowProduct.rows v)
  let m3:=rows 0 m2 (sourceProduct.rows v)
  let y:=rowWeight L s small T z p g x pick
  let q:AlgebraWord f w ell:=SelectedPacket.sourcePowers L s β p g x
  obtain ⟨_,_,_,_,ia,ar,tr,_,_,_,pr⟩:=rooms v
  change accumulatorT.eval v+NativeJetStore.size w ell (n+1)≤temporaryT.eval v at ar
  change temporaryT.eval v+NativeJetStore.size w ell (n+1)≤bufferT.eval v at tr
  have seedRoom:zeroT.eval v+w≤accumulatorT.eval v:=by rw [accumulator_value];rfl
  have seed:=PermissionJetRingOne.initialized f hm degree w ell (zeroT.eval v) (accumulatorT.eval v) m seedRoom
  have seeded:(∀j:ℕ,j<zeroT.eval v → m1 j=m j) ∧ rep f hm degree m1 (accumulatorT.eval v) (1:AlgebraWord f w ell):=by
    simpa only [m1,unit,PermissionJetSeedFile.printed,Term.times_value,Term.plus,Term.eval,Bin.eval] using seed
  have keep1:∀j:ℕ,j < inputT.eval v → m1 j=m j:=by
    intro j hj
    apply seeded.1
    rw [zero_value]
    omega
  have data1:=Input.frame f hm degree L s β p g order x z H groupWidth choiceWidth T m m1 _ data keep1
  have fields1:=read_source f L s β p g order x H groupWidth choiceWidth T.val m1 data1.source
  have rows_:=rows_called f hm degree L s printed small T active p g order x pick z
    H groupWidth choiceWidth m1 1 choiceBound data1.choices data1.rowFields fields1.1 data1.payload data1.flags fields1.2.1 seeded.2
  have product_:rep f hm degree m2 (accumulatorT.eval v) y:=by
    simpa only [one_mul] using rows_.2
  have keep2:∀j:ℕ,j < inputT.eval v → m2 j=m j:=by
    intro j hj
    exact (rows_.1 j (hj.trans ia)).trans (keep1 j hj)
  have data2:=Input.frame f hm degree L s β p g order x z H groupWidth choiceWidth T m m2 _ data keep2
  have powers:=source_called f hm degree L s small β p g order x H groupWidth choiceWidth T.val width groupFit m2 data2.source
  have powersKeep:∀j:ℕ,j<baseT.eval v → (j<temporaryT.eval v ∨ temporaryT.eval v+NativeJetStore.size w ell (n+1)≤j) →
      m3 j=m2 j:=powers.1
  have bufferRoom:bufferT.eval v≤baseT.eval v:=by have h:=base_value v;omega
  have ab:accumulatorT.eval v≤bufferT.eval v:=by omega
  have tb:temporaryT.eval v≤baseT.eval v:=by omega
  have product3:rep f hm degree m3 (accumulatorT.eval v) y:=by
    apply NativeJetStore.range_frame f hm degree y (m:=m2) ?_ product_
    intro j _ hj
    exact powersKeep j (by omega) (Or.inl (by omega))
  have keep3:∀j:ℕ,j < inputT.eval v → m3 j=m j:=by
    intro j hj
    exact (powersKeep j (by omega) (Or.inl (by omega))).trans (keep2 j hj)
  have data3:=Input.frame f hm degree L s β p g order x z H groupWidth choiceWidth T m m3 _ data keep3
  have fields3:=read_source f L s β p g order x H groupWidth choiceWidth T.val m3 data3.source
  have coefficientsFit:coefficientsT.eval v+w*(n+1)≤bufferT.eval v:=by
    have e:=coefficient_end v
    have s:=(rooms v).1
    change coefficientsT.eval v+(n+1)*w=sourceT.eval v at e
    rw [Nat.mul_comm w (n+1)]
    omega
  have coefficients:view m3 (coefficientsT.eval v) (w*(n+1))=
      words w (n+1) (fun i=>if hi:i<n+1 then (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) ⟨i,hi⟩ else 0):=by
    simpa only [Nat.mul_comm w (n+1)] using fields3.2.1
  have multiplied:=NativeJetProductCall.called (.var 0) (.var 1) (.var 2)
    accumulatorT temporaryT coefficientsT bufferT baseT accumulatorT v f hm degree rfl m3 y q
    (by change accumulatorT.eval v+NativeJetStore.size w ell (n+1)≤bufferT.eval v;omega) tr coefficientsFit
    (by simpa only [NativeJetProductCall.length_value,Term.eval] using pr)
    (by change accumulatorT.eval v+NativeJetStore.size w ell (n+1)≤baseT.eval v;omega) product3 powers.2 coefficients
  have ran:(∀j:ℕ,j<bufferT.eval v → (j<accumulatorT.eval v ∨
      accumulatorT.eval v+NativeJetStore.size w ell (n+1)≤j) → rows 0 m3 (multiply.rows v) j=m3 j) ∧
      rep f hm degree (rows 0 m3 (multiply.rows v)) (accumulatorT.eval v) (y*q):=by
    simpa only [multiply] using multiplied
  have whole:rows 0 m (good.rows v)=rows 0 m3 (multiply.rows v):=by
    rw [good]
    exact NativeFamilySequencing.five .empty unit rowProduct sourceProduct multiply v m
  dsimp only
  rw [whole]
  refine ⟨?_,ran.2⟩
  intro j hj
  change j < inputT.eval v at hj
  exact (ran.1 j (by omega) (Or.inl (hj.trans ia))).trans (keep3 j hj)

#print axioms good_value
end Paper7.NativePacketWeight
