import Paper7.NativeOriginalMatrixCall
import Paper7.NativeJetMask

/-! Read one actual column, compute its original matrix coefficient,
mask by its actual witness bit and add to the live row accumulator. -/
namespace Paper7.NativeMatrixRow
open NativeBinary NativeCauchy NativePackets NativeCauchyMachine NativeOriginalMatrix
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

@[irreducible] def stage (w ell n a L t rowAt colAt dataAt buffer base acc temp flag:Term k):Family k:=
  .seq (.seq (NativeOriginalMatrix.call w ell n a L t rowAt colAt dataAt buffer base temp)
    (NativeJetMask.storeT w ell (n.plus (.constant 1)) temp flag temp base))
    (NativeJetStore.linearT true w ell (n.plus (.constant 1)) acc temp acc base)

theorem stage_value (w ell n a L t rowAt colAt dataAt buffer base acc temp flag:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    {B:ℕ} (G:Layout (a.eval v) B) (T:Word (a.eval v+1)) (p:Fin B)
    (i:Fin (G.rows p)) (j:Fin (G.cols p)) (z y:AlgebraWord f (w.eval v) (ell.eval v)) (m:ℤ→Bool)
    (power:L.eval v=2^(a.eval v)) (tv:t.eval v=T.val)
    (rowfit:rowAt.eval v+(a.eval v+1)≤acc.eval v)
    (colfit:colAt.eval v+(a.eval v+1)≤acc.eval v)
    (datafit:dataAt.eval v+(payloadT w ell n).eval v≤acc.eval v)
    (flagfit:flag.eval v<acc.eval v)
    (banks:acc.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤temp.eval v)
    (tempfit:temp.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (space:buffer.eval v+(sourceLengthT w ell n a).eval v≤base.eval v)
    (row:view m (rowAt.eval v) (a.eval v+1)=(BitStream.low (a.eval v+1) (G.rowSlot p i).val []).reverse)
    (col:view m (colAt.eval v) (a.eval v+1)=(BitStream.low (a.eval v+1) (G.colSlot p j).val []).reverse)
    (data:view m (dataAt.eval v) ((payloadT w ell n).eval v)=
      PermissionJetInverseSource.file (ell.eval v) (array f hm degree z)
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f))
    (current:rep f hm degree m (acc.eval v) y):
    let out:=rows 0 m ((stage w ell n a L t rowAt colAt dataAt buffer base acc temp flag).rows v)
    (∀q:ℕ,q<acc.eval v → out q=m q) ∧
      rep f hm degree out (acc.eval v) (y+if m (flag.eval v) then weights G T z p i j else 0):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  let m1:=rows 0 m ((NativeOriginalMatrix.call w ell n a L t rowAt colAt dataAt buffer base temp).rows v)
  have calculated:=NativeOriginalMatrix.called w ell n a L t rowAt colAt dataAt buffer base temp v
    f hm degree nd G T p i j z m power tv (by omega) (by omega) (by omega) space (by omega) row col data
  have old1 (q:ℕ) (hq:q<temp.eval v):m1 q=m q:=
    calculated.1 q (by omega) (Or.inl hq)
  have current1:=PermissionJetRingRegisters.unchanged f hm degree y old1 banks current
  have flag1:m1 (flag.eval v)=m (flag.eval v):=old1 _ (by omega)
  let m2:=rows 0 m1 (NativeJetMask.store (w.eval v) (ell.eval v) (r+1)
    (temp.eval v) (flag.eval v) (temp.eval v) (base.eval v))
  have masked:=NativeJetMask.stored f hm degree m1 (temp.eval v) (flag.eval v) (temp.eval v)
    (base.eval v) (weights G T z p i j) (by omega) (by omega) (by omega) calculated.2
  dsimp only at masked
  rw [flag1] at masked
  have current2:=NativeJetStore.keep f hm degree y masked.1 (by omega) (Or.inl banks) current1
  have old2 (q:ℕ) (hq:q<acc.eval v):m2 q=m q:=
    (masked.1 q (by omega) (Or.inl (by omega))).trans (old1 q (by omega))
  have added:=NativeJetStore.linear_value f hm degree true m2 (acc.eval v) (temp.eval v)
    (acc.eval v) (base.eval v) y (if m (flag.eval v) then weights G T z p i j else 0)
    (by omega) (by omega) (by omega) current2 masked.2
  dsimp only
  rw [stage]
  simp only [Family.rows,rows_append,NativeJetMask.printed,NativeJetStore.linear_rows,
    Term.plus,Term.eval,Bin.eval,nd]
  refine ⟨?_,?_⟩
  · intro q hq
    exact (added.1 q (by omega) (Or.inl hq)).trans (old2 q hq)
  · simpa only [act,if_true] using added.2

#print axioms stage_value
end Paper7.NativeMatrixRow
