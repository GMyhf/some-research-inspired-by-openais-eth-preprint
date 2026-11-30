import Paper7.NativeChosenRowProgram
import Paper7.NativeJetRangeFrame

/-! The zero choice is the original constant literal of the row,
read and computed from exactly the same original local assignment. -/
namespace Paper7.NativeChosenRow
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

theorem constant_value (w ell n a bound t N R K period choiceWidth choiceAt rowAt columnsAt dataAt flag buffer base dest:Term k)
    (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    {B d groups:ℕ} {G:Layout (a.eval v) B} (L:TileMap G d groups) (s:Symbols B groups) (printed:Printed L s)
    (T:Word (a.eval v+1)) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g))
    (order:Fin (N.eval v)≃Cols L p g) (bits:Cols L p g→Bool)
    (z:AlgebraWord f (w.eval v) (ell.eval v)) (m:ℤ→Bool)
    (power:bound.eval v=2^(a.eval v)) (tv:t.eval v=T.val)
    (rowfit:rowAt.eval v+(a.eval v+1)≤buffer.eval v)
    (columnsfit:columnsAt.eval v+(NativeLocalRow.columnsLengthT a N).eval v≤buffer.eval v)
    (datafit:dataAt.eval v+(NativeOriginalMatrix.payloadT w ell n).eval v≤buffer.eval v)
    (space:buffer.eval v+(NativeLocalRow.sourceLengthT w ell n a N).eval v≤base.eval v)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (flagfit:flag.eval v<dest.eval v)
    (choiceBound:(NativeBinaryChoice.limit R K).eval v≤2^(choiceWidth.eval v+1))
    (row:view m (rowAt.eval v) (a.eval v+1)=(BitStream.low (a.eval v+1) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse)
    (columns:view m (columnsAt.eval v) ((NativeLocalRow.columnsLengthT a N).eval v)=
      NativeMoment.indexFile (a.eval v+1) (N.eval v)
        (NativeMoment.natFile (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val))++
      NativeMoment.flagFile (N.eval v) (NativeMoment.boolFile (fun j=>bits (order j))))
    (data:view m (dataAt.eval v) ((NativeOriginalMatrix.payloadT w ell n).eval v)=
      PermissionJetInverseSource.file (ell.eval v) (array f hm degree z)
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f))
    (choice:view m (choiceAt.eval v) (choiceWidth.eval v+1)=(BitStream.low (choiceWidth.eval v+1) 0 []).reverse):
    let out:=rows 0 m ((family w ell n a bound t N R K period choiceWidth choiceAt rowAt columnsAt dataAt flag buffer base dest).rows v)
    (∀j:ℕ,j<buffer.eval v →
      (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
      rep f hm degree out (dest.eval v) (if m (flag.eval v) then localVal L s T z p g i bits else 1-localVal L s T z p g i bits):=by
  let F:=NativeLocalRowFactor.call w ell n a bound t N rowAt columnsAt dataAt flag buffer base dest
  let M:=mode w ell n a bound t period rowAt dataAt flag buffer base dest
  have selected:=NativeBinaryChoice.zero R K choiceWidth choiceAt buffer F M v m choiceBound choice
  have ceiling:=NativeFieldChoice.live_bound (NativeBinaryChoice.body R K F M) (NativeBinaryChoice.limit R K) buffer v
  have original:=NativeLocalRowFactor.called w ell n a bound t N rowAt columnsAt dataAt flag buffer base dest v
    f hm degree nd L s printed T p g i order bits z m power tv rowfit columnsfit datafit space destfit flagfit row columns data
  dsimp only
  refine ⟨fun j hj away=>(selected j (by omega)).trans (original.1 j hj away),?_⟩
  exact NativeJetStore.range_frame f hm degree _ (fun j _ upper=>selected j (by omega)) original.2

#print axioms constant_value
end Paper7.NativeChosenRow
