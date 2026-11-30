import Paper7.NativePacketWeightProgram

/-! Every rejected physical code vector returns the complete zero word.
This conclusion does not assume that a rejected code has a legal target. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

theorem rejected (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (z:AlgebraWord f w ell) (H groupWidth choiceWidth:ℕ) (T:Word (a+1))
    (width:∀h r k,dense β p h r k<2^H) (choiceBound:2^(d+1)*K+1≤2^(choiceWidth+1))
    (m:ℤ→Bool) (codes:Fin (L.rows p g)→ℕ) (bounds:∀i,codes i<2^(choiceWidth+1))
    (data:Input f hm degree L s β p g order x z H groupWidth choiceWidth T m codes)
    (no:¬∃pick:Fin (L.rows p g)→Option (Target s p g d K),
      (∀i,NativeChosenRow.choiceCode (pick i)=codes i) ∧ ModeChoices.degreeOf pick=β p g):
    let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
    let out:=rows 0 m (program.rows v)
    rep f hm degree out (accumulatorT.eval v) (0:AlgebraWord f w ell):=by
  let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
  let m1:=rows 0 m (verdict.rows v)
  let clear:=zeroTemplate sizeT accumulatorT
  let m2:=rows 0 m1 (clear.rows v)
  let guard:=NativeGuardLive.code good inputT (accumulatorT.plus sizeT)
  have checked:=verdict_value f hm degree L s β p g order x z H groupWidth choiceWidth T
    width choiceBound m codes bounds data
  have bit1:m1 (inputT.eval v)=false:=by
    cases h:m1 (inputT.eval v) with
    | false=>rfl
    | true=>
      obtain ⟨pick,yes,_⟩:=checked.2.mp h
      exact (no ⟨pick,yes⟩).elim
  have ia:inputT.eval v<accumulatorT.eval v:=(rooms v).2.2.2.2.1
  have clearRows:clear.rows v=zeroRows (NativeJetStore.size w ell (n+1)) (accumulatorT.eval v):=by
    rw [zero_template,size_value]
    rfl
  have zero:=NativeJetZero.initialized f hm degree w ell (accumulatorT.eval v) m1
  have cleared:(∀j:ℕ,(j<accumulatorT.eval v ∨ accumulatorT.eval v+NativeJetStore.size w ell (n+1)≤j) → m2 j=m1 j) ∧
      rep f hm degree m2 (accumulatorT.eval v) (0:AlgebraWord f w ell):=by
    simpa only [m2,clearRows] using zero
  have bit2:m2 (inputT.eval v)=false:=(cleared.1 _ (Or.inl ia)).trans bit1
  have result:rep f hm degree (rows 0 m2 (guard.rows v)) (accumulatorT.eval v) (0:AlgebraWord f w ell):=by
    apply NativeJetStore.range_frame f hm degree (0:AlgebraWord f w ell) (m:=m2) ?_ cleared.2
    intro j _ hj
    have inside:j≤(accumulatorT.plus sizeT).eval v:=by
      change j≤accumulatorT.eval v+sizeT.eval v
      rw [size_value]
      change j≤accumulatorT.eval v+NativeJetStore.size w ell (n+1)
      omega
    have at_:=NativeGuardLive.value good inputT (accumulatorT.plus sizeT) v m2 j inside
    simpa only [bit2,Bool.false_eq_true,if_false] using at_
  have whole:rows 0 m (program.rows v)=rows 0 m2 (guard.rows v):=by
    rw [program]
    exact NativeBooleanMemory.three verdict clear guard v m
  dsimp only
  rw [whole]
  exact result

#print axioms rejected
end Paper7.NativePacketWeight
