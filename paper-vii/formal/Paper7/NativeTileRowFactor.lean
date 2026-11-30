import Paper7.NativeOriginalTileCall
import Paper7.NativeJetLiteral

/-! The nonconstant row-choice factor uses the actual original row
bit to choose the computed original mode coefficient or its negative. -/
namespace Paper7.NativeTileRowFactor
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles NativeCauchyMachine
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

@[irreducible] def call (w ell n a bound t tile period count rowAt dataAt flag buffer base dest:Term k):Family k:=
  .seq (NativeOriginalTile.call w ell n a bound t tile period count rowAt dataAt buffer base dest)
    (NativeJetLiteral.codeT false w ell (n.plus (.constant 1)) dest flag dest base)

theorem called (w ell n a bound t tile period count rowAt dataAt flag buffer base dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    {B d groups:ℕ} {G:Layout (a.eval v) B} (L:TileMap G d groups) (small:d<a.eval v)
    (T:Word (a.eval v+1)) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (u:Fin (2^(d+1)))
    (cross:¬(2:ℤ)^(d+1)∣gap T (anchor L small p g i u)) (z:AlgebraWord f (w.eval v) (ell.eval v)) (m:ℤ→Bool)
    (power:bound.eval v=2^(a.eval v)) (tv:t.eval v=T.val) (uv:tile.eval v=u.val) (period_:period.eval v=2^(d+1))
    (rowfit:rowAt.eval v+(a.eval v+1)≤buffer.eval v)
    (datafit:dataAt.eval v+(NativeOriginalMatrix.payloadT w ell n).eval v≤buffer.eval v)
    (space:buffer.eval v+(NativeOriginalTile.sourceLengthT w ell n a).eval v≤base.eval v)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (flagfit:flag.eval v<dest.eval v)
    (row:view m (rowAt.eval v) (a.eval v+1)=(BitStream.low (a.eval v+1) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse)
    (data:view m (dataAt.eval v) ((NativeOriginalMatrix.payloadT w ell n).eval v)=
      PermissionJetInverseSource.file (ell.eval v) (array f hm degree z)
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)):
    let out:=rows 0 m ((call w ell n a bound t tile period count rowAt dataAt flag buffer base dest).rows v)
    (∀j:ℕ,j<buffer.eval v →
      (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
      rep f hm degree out (dest.eval v)
        (if m (flag.eval v) then coefAt L small T z p g i u (count.eval v) else -coefAt L small T z p g i u (count.eval v)):=by
  let mid:=rows 0 m ((NativeOriginalTile.call w ell n a bound t tile period count rowAt dataAt buffer base dest).rows v)
  have first:=NativeOriginalTile.called w ell n a bound t tile period count rowAt dataAt buffer base dest v
    f hm degree nd L small T p g i u cross z m power tv uv period_ rowfit datafit space (by omega) row data
  have bit_:mid (flag.eval v)=m (flag.eval v):=first.1 _ (by omega) (Or.inl flagfit)
  have signed:=NativeJetLiteral.value f hm degree false mid (dest.eval v) (flag.eval v) (dest.eval v)
    (base.eval v) (coefAt L small T z p g i u (count.eval v)) (by omega) (by omega) (by omega) first.2
  dsimp only at signed ⊢
  rw [bit_] at signed
  rw [call]
  simp only [Family.rows,rows_append,NativeJetLiteral.printed,Term.plus,Term.eval,Bin.eval,nd]
  refine ⟨fun j hj away=>(signed.1 j (by omega) away).trans (first.1 j hj away),?_⟩
  simpa only [Bool.false_eq_true,if_false,zero_sub] using signed.2

#print axioms called
end Paper7.NativeTileRowFactor
