import Paper7.NativeChosenRowProgram
import Paper7.NativeJetRangeFrame

/-! A legal nonzero binary choice executes the exact original signed
mode factor. No decoding or coefficient value is supplied as advice. -/
namespace Paper7.NativeChosenRow
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

theorem mode_value (w ell n a bound t N R K period choiceWidth choiceAt rowAt columnsAt dataAt flag buffer base dest:Term k)
    (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    {B d groups:ℕ} {G:Layout (a.eval v) B} (L:TileMap G d groups) (small:d<a.eval v)
    (T:Word (a.eval v+1)) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (u:Tile d) (count:ℕ)
    (cross:¬(2:ℤ)^(d+1)∣gap T (anchor L small p g i u))
    (z:AlgebraWord f (w.eval v) (ell.eval v)) (m:ℤ→Bool)
    (power:bound.eval v=2^(a.eval v)) (tv:t.eval v=T.val) (period_:period.eval v=2^(d+1))
    (tilefit:u.val<R.eval v) (modefit:count<K.eval v)
    (rowfit:rowAt.eval v+(a.eval v+1)≤buffer.eval v)
    (datafit:dataAt.eval v+(NativeOriginalMatrix.payloadT w ell n).eval v≤buffer.eval v)
    (space:buffer.eval v+(NativeOriginalTile.sourceLengthT w ell n a).eval v≤base.eval v)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (flagfit:flag.eval v<dest.eval v)
    (choiceBound:(NativeBinaryChoice.limit R K).eval v≤2^(choiceWidth.eval v+1))
    (row:view m (rowAt.eval v) (a.eval v+1)=(BitStream.low (a.eval v+1) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse)
    (data:view m (dataAt.eval v) ((NativeOriginalMatrix.payloadT w ell n).eval v)=
      PermissionJetInverseSource.file (ell.eval v) (array f hm degree z)
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f))
    (choice:view m (choiceAt.eval v) (choiceWidth.eval v+1)=
      (BitStream.low (choiceWidth.eval v+1) (NativePublicChoice.code (K.eval v) u.val count) []).reverse):
    let out:=rows 0 m ((family w ell n a bound t N R K period choiceWidth choiceAt rowAt columnsAt dataAt flag buffer base dest).rows v)
    (∀j:ℕ,j<buffer.eval v →
      (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
      rep f hm degree out (dest.eval v)
        (if m (flag.eval v) then coefAt L small T z p g i u count else -coefAt L small T z p g i u count):=by
  let F:=NativeLocalRowFactor.call w ell n a bound t N rowAt columnsAt dataAt flag buffer base dest
  let M:=mode w ell n a bound t period rowAt dataAt flag buffer base dest
  have selected:=NativeBinaryChoice.pair R K choiceWidth choiceAt buffer F M v m u.val count
    tilefit modefit choiceBound choice
  rw [mode_rows] at selected
  have ceiling:=NativeFieldChoice.live_bound (NativeBinaryChoice.body R K F M) (NativeBinaryChoice.limit R K) buffer v
  let inputs:Fin 15→ℕ:=![w.eval v,ell.eval v,n.eval v,a.eval v,bound.eval v,t.eval v,u.val,period.eval v,count,
    rowAt.eval v,dataAt.eval v,flag.eval v,buffer.eval v,base.eval v,dest.eval v]
  have original:=NativeTileRowFactor.called (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
    (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) inputs
    f hm degree nd L small T p g i u cross z m power tv rfl period_ rowfit datafit space destfit flagfit row data
  dsimp only
  refine ⟨fun j hj away=>(selected j (by omega)).trans (original.1 j hj away),?_⟩
  exact NativeJetStore.range_frame f hm degree _ (fun j _ upper=>selected j (by omega)) original.2

#print axioms mode_value
end Paper7.NativeChosenRow
