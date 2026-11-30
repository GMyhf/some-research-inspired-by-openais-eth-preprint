import Paper7.NativeLocalRowCall
import Paper7.NativeJetLiteral

/-! The constant row-choice factor uses the actual original row bit
to choose the full original local row value or its literal complement. -/
namespace Paper7.NativeLocalRowFactor
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles NativeCauchyMachine ModeLabels SelectedRows
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

@[irreducible] def call (w ell n a bound t N rowAt columnsAt dataAt flag buffer base dest:Term k):Family k:=
  .seq (NativeLocalRow.call w ell n a bound t N rowAt columnsAt dataAt buffer base dest)
    (NativeJetLiteral.codeT true w ell (n.plus (.constant 1)) dest flag dest base)

theorem called (w ell n a bound t N rowAt columnsAt dataAt flag buffer base dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    {B d groups:ℕ} {G:Layout (a.eval v) B} (L:TileMap G d groups) (s:Symbols B groups) (printed:Printed L s)
    (T:Word (a.eval v+1)) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g))
    (order:Fin (N.eval v)≃Cols L p g) (bits:Cols L p g→Bool) (z:AlgebraWord f (w.eval v) (ell.eval v)) (m:ℤ→Bool)
    (power:bound.eval v=2^(a.eval v)) (tv:t.eval v=T.val)
    (rowfit:rowAt.eval v+(a.eval v+1)≤buffer.eval v)
    (columnsfit:columnsAt.eval v+(NativeLocalRow.columnsLengthT a N).eval v≤buffer.eval v)
    (datafit:dataAt.eval v+(NativeOriginalMatrix.payloadT w ell n).eval v≤buffer.eval v)
    (space:buffer.eval v+(NativeLocalRow.sourceLengthT w ell n a N).eval v≤base.eval v)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (flagfit:flag.eval v<dest.eval v)
    (row:view m (rowAt.eval v) (a.eval v+1)=(BitStream.low (a.eval v+1) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse)
    (columns:view m (columnsAt.eval v) ((NativeLocalRow.columnsLengthT a N).eval v)=
      NativeMoment.indexFile (a.eval v+1) (N.eval v)
        (NativeMoment.natFile (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val))++
      NativeMoment.flagFile (N.eval v) (NativeMoment.boolFile (fun j=>bits (order j))))
    (data:view m (dataAt.eval v) ((NativeOriginalMatrix.payloadT w ell n).eval v)=
      PermissionJetInverseSource.file (ell.eval v) (array f hm degree z)
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)):
    let out:=rows 0 m ((call w ell n a bound t N rowAt columnsAt dataAt flag buffer base dest).rows v)
    (∀j:ℕ,j<buffer.eval v →
      (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
      rep f hm degree out (dest.eval v)
        (if m (flag.eval v) then localVal L s T z p g i bits else 1-localVal L s T z p g i bits):=by
  let mid:=rows 0 m ((NativeLocalRow.call w ell n a bound t N rowAt columnsAt dataAt buffer base dest).rows v)
  have first:=NativeLocalRow.called w ell n a bound t N rowAt columnsAt dataAt buffer base dest v
    f hm degree nd L s printed T p g i order bits z m power tv rowfit columnsfit datafit space (by omega) row columns data
  have bit_:mid (flag.eval v)=m (flag.eval v):=first.1 _ (by omega) (Or.inl flagfit)
  have signed:=NativeJetLiteral.value f hm degree true mid (dest.eval v) (flag.eval v) (dest.eval v)
    (base.eval v) (localVal L s T z p g i bits) (by omega) (by omega) (by omega) first.2
  dsimp only at signed ⊢
  rw [bit_] at signed
  rw [call]
  simp only [Family.rows,rows_append,NativeJetLiteral.printed,Term.plus,Term.eval,Bin.eval,nd]
  refine ⟨fun j hj away=>(signed.1 j (by omega) away).trans (first.1 j hj away),?_⟩
  simpa only [if_true] using signed.2

#print axioms called
end Paper7.NativeLocalRowFactor
