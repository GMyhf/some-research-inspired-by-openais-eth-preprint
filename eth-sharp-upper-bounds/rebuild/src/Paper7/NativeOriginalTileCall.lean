import Paper7.NativeOriginalTileProgram

/-! Reusable whole-coordinate original tile calls assemble the actual
row field and original payload, then run a freshly cleared callee. -/
namespace Paper7.NativeOriginalTile
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles NativeCauchyMachine
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def callParams (w ell n a L t tile period count:Term k):Fin 9→Term k:=
  ![w,ell,n,a,L,t,tile,period,count]
@[irreducible] def call (w ell n a L t tile period count rowAt dataAt buffer base dest:Term k):Family k:=
  .seq (NativeSourceTriple.codeT (a.plus (.constant 1)) (.constant 0) (NativeOriginalMatrix.payloadT w ell n)
    rowAt (.constant 0) dataAt buffer)
    (NativeFamilyJetCall.code family (callParams w ell n a L t tile period count) w ell n
      (sourceLengthT w ell n a) buffer base (sourceLengthT w ell n a) dest)

theorem callParams_value (w ell n a L t tile period count:Term k) (v:Fin k→ℕ):
    Family.Window.args (callParams w ell n a L t tile period count) v=
      ![w.eval v,ell.eval v,n.eval v,a.eval v,L.eval v,t.eval v,tile.eval v,period.eval v,count.eval v]:=by
  funext i;fin_cases i <;> rfl

theorem called (w ell n a bound t tile period count rowAt dataAt buffer base dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    {B d groups:ℕ} {G:Layout (a.eval v) B} (L:TileMap G d groups) (small:d<a.eval v)
    (T:Word (a.eval v+1)) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (u:Fin (2^(d+1)))
    (cross:¬(2:ℤ)^(d+1)∣gap T (anchor L small p g i u)) (z:AlgebraWord f (w.eval v) (ell.eval v)) (m:ℤ→Bool)
    (power:bound.eval v=2^(a.eval v)) (tv:t.eval v=T.val) (uv:tile.eval v=u.val) (period_:period.eval v=2^(d+1))
    (rowfit:rowAt.eval v+(a.eval v+1)≤buffer.eval v)
    (datafit:dataAt.eval v+(NativeOriginalMatrix.payloadT w ell n).eval v≤buffer.eval v)
    (space:buffer.eval v+(sourceLengthT w ell n a).eval v≤base.eval v)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤base.eval v)
    (row:view m (rowAt.eval v) (a.eval v+1)=(BitStream.low (a.eval v+1) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse)
    (data:view m (dataAt.eval v) ((NativeOriginalMatrix.payloadT w ell n).eval v)=
      PermissionJetInverseSource.file (ell.eval v) (array f hm degree z)
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)):
    let out:=rows 0 m ((call w ell n a bound t tile period count rowAt dataAt buffer base dest).rows v)
    (∀j:ℕ,j<buffer.eval v →
      (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
      rep f hm degree out (dest.eval v) (coefAt L small T z p g i u (count.eval v)):=by
  let h:=a.eval v+1
  let bs:=(BitStream.low h (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse
  let xs:=bs++PermissionJetInverseSource.file (ell.eval v) (array f hm degree z)
    (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)
  let mid:=rows 0 m (NativeSourceTriple.code h 0 ((NativeOriginalMatrix.payloadT w ell n).eval v)
    (rowAt.eval v) 0 (dataAt.eval v) (buffer.eval v))
  have prepared:=NativeSourceTriple.value h 0 ((NativeOriginalMatrix.payloadT w ell n).eval v)
    (rowAt.eval v) 0 (dataAt.eval v) (buffer.eval v) m rowfit (by omega) datafit
  have length_:(sourceLengthT w ell n a).eval v=xs.length:=by
    rw [source_length,nd,List.length_append]
    have rawlen:=(PermissionJetInverseSource.raw (ell.eval v) (array f hm degree z)
      (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)).1
    simp only [bs,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
    rw [rawlen]
    rfl
  have source:view mid (buffer.eval v) ((sourceLengthT w ell n a).eval v)=xs:=by
    change view mid (buffer.eval v) (h+(NativeOriginalMatrix.payloadT w ell n).eval v)=xs
    have got:=prepared.2
    simp only [Nat.add_zero,view,List.append_nil] at got
    exact got.trans (by rw [row,data])
  have target:rep f hm degree (rows 0 (NativeBinary.memory xs)
      (family.rows (Family.Window.args (callParams w ell n a bound t tile period count) v)))
      ((sourceLengthT w ell n a).eval v) (coefAt L small T z p g i u (count.eval v)):=by
    rw [callParams_value,power,tv,uv,period_,source_length,nd]
    exact source_output f hm degree L small T p g i u (count.eval v) cross z
  have ran:=NativeFamilyJetCall.value family (callParams w ell n a bound t tile period count) w ell n
    (sourceLengthT w ell n a) buffer base (sourceLengthT w ell n a) dest v f hm degree nd mid xs
    (coefAt L small T z p g i u (count.eval v)) length_ space source destfit target
  dsimp only
  rw [call]
  simp only [Family.rows,rows_append,NativeSourceTriple.printed,Term.plus,Term.eval,Bin.eval]
  exact ⟨fun j hj away=>(ran.1 j (by omega) away).trans (prepared.1 j hj),ran.2⟩

#print axioms called
end Paper7.NativeOriginalTile
