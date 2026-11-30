import Paper7.NativePacketWeightGood
import Paper7.NativePacketWeightVerdict

/-! The actual complete program first checks its input choices, physically
zeros every output coordinate, and executes the original product only under
the real verdict bit. Its returned ring value is the original filtered weight. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

theorem program_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (pick:Fin (L.rows p g)→Option (Target s p g d K)) (z:AlgebraWord f w ell)
    (H groupWidth choiceWidth:ℕ) (width:∀h r k,dense β p h r k<2^H)
    (groupFit:groups≤2^(groupWidth+1)) (choiceBound:2^(d+1)*K+1≤2^(choiceWidth+1)) (m:ℤ→Bool)
    (data:Input f hm degree L s β p g order x z H groupWidth choiceWidth T m
      (fun i=>NativeChosenRow.choiceCode (pick i))):
    let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
    let out:=rows 0 m (program.rows v)
    (∀j:ℕ,j < inputT.eval v → out j=m j) ∧ rep f hm degree out (accumulatorT.eval v)
      (if ModeChoices.degreeOf pick=β p g then
        rowWeight L s small T z p g x pick*SelectedPacket.sourcePowers L s β p g x else 0):=by
  classical
  let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
  let m1:=rows 0 m (verdict.rows v)
  let clear:=zeroTemplate sizeT accumulatorT
  let m2:=rows 0 m1 (clear.rows v)
  let guard:=NativeGuardLive.code good inputT (accumulatorT.plus sizeT)
  let weight:=rowWeight L s small T z p g x pick*SelectedPacket.sourcePowers L s β p g x
  have checked:=verdict_choice f hm degree L s β p g order x z H groupWidth choiceWidth T width choiceBound m pick data
  have ia:inputT.eval v<accumulatorT.eval v:=(rooms v).2.2.2.2.1
  have clearRows:clear.rows v=zeroRows (NativeJetStore.size w ell (n+1)) (accumulatorT.eval v):=by
    rw [zero_template,size_value]
    rfl
  have zero:=NativeJetZero.initialized f hm degree w ell (accumulatorT.eval v) m1
  have cleared:(∀j:ℕ,(j<accumulatorT.eval v ∨ accumulatorT.eval v+NativeJetStore.size w ell (n+1)≤j) → m2 j=m1 j) ∧
      rep f hm degree m2 (accumulatorT.eval v) (0:AlgebraWord f w ell):=by
    simpa only [m2,clearRows] using zero
  have keep2:∀j:ℕ,j < inputT.eval v → m2 j=m j:=by
    intro j hj
    exact (cleared.1 j (Or.inl (hj.trans ia))).trans (checked.1 j hj)
  have data2:=Input.frame f hm degree L s β p g order x z H groupWidth choiceWidth T m m2 _ data keep2
  have valid:=good_value f hm degree L s printed small T active β p g order x pick z
    H groupWidth choiceWidth width groupFit choiceBound m2 data2
  have result:=NativeGuardLive.represented good inputT (accumulatorT.plus sizeT) accumulatorT v f hm degree w ell m2 weight
    (by simp only [Term.plus,Term.eval,Bin.eval,size_value]
        change accumulatorT.eval v+NativeJetStore.size w ell (n+1)≤accumulatorT.eval v+NativeJetStore.size w ell (n+1)+1
        omega) cleared.2 (fun _=>valid.2)
  have bit:m2 (inputT.eval v)=decide (ModeChoices.degreeOf pick=β p g):=
    (cleared.1 _ (Or.inl ia)).trans checked.2
  rw [bit] at result
  simp only [decide_eq_true_eq] at result
  have keepGuard:∀j:ℕ,j < inputT.eval v → rows 0 m2 (guard.rows v) j=m2 j:=by
    intro j hj
    have inside:j≤(accumulatorT.plus sizeT).eval v:=by
      simp only [Term.plus,Term.eval,Bin.eval]
      omega
    have at_:=NativeGuardLive.value good inputT (accumulatorT.plus sizeT) v m2 j inside
    rw [at_]
    split_ifs
    · exact valid.1 j hj
    · rfl
  have whole:rows 0 m (program.rows v)=rows 0 m2 (guard.rows v):=by
    rw [program]
    exact NativeBooleanMemory.three verdict clear guard v m
  dsimp only
  rw [whole]
  exact ⟨fun j hj=>(keepGuard j hj).trans (keep2 j hj),result⟩

#print axioms program_value
end Paper7.NativePacketWeight
