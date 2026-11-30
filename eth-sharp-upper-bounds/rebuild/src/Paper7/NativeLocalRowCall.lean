import Paper7.NativeOriginalLocalRow
import Paper7.NativeOriginalMatrixCall

/-! A reusable call computes the entire original local row from one
actual row field, all actual local columns and bits, and the original
ring payload. The complete result returns to the caller's register. -/
namespace Paper7.NativeLocalRow
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def columnsLengthT (a N:Term k):Term k:=(N.times (a.plus (.constant 1))).plus N
def sourceLengthT (w ell n a N:Term k):Term k:=
  ((a.plus (.constant 1)).plus (columnsLengthT a N)).plus (NativeOriginalMatrix.payloadT w ell n)
def parameters (w ell n a bound t N:Term k):Fin 7→Term k:=![w,ell,n,a,bound,t,N]
@[irreducible] def call (w ell n a bound t N rowAt columnsAt dataAt buffer base dest:Term k):Family k:=
  .seq (NativeSourceTriple.codeT (a.plus (.constant 1)) (columnsLengthT a N) (NativeOriginalMatrix.payloadT w ell n)
    rowAt columnsAt dataAt buffer)
    (NativeFamilyJetCall.code NativeMatrixRow.machineFamily (parameters w ell n a bound t N)
      w ell n (sourceLengthT w ell n a N) buffer base (NativeMatrixRow.accumulatorT w ell n a N) dest)

theorem source_length (w ell n a N:Term k) (v:Fin k→ℕ):
    (sourceLengthT w ell n a N).eval v=(a.eval v+1)+(N.eval v*(a.eval v+1)+N.eval v)+
      w.eval v*(ell.eval v*(n.eval v+1)+(n.eval v+1)):=by
  simp only [sourceLengthT,columnsLengthT,Term.plus,Term.times_value,Term.eval,Bin.eval,NativeOriginalMatrix.payload_value]
theorem parameters_value (w ell n a bound t N:Term k) (v:Fin k→ℕ):
    Family.Window.args (parameters w ell n a bound t N) v=
      ![w.eval v,ell.eval v,n.eval v,a.eval v,bound.eval v,t.eval v,N.eval v]:=by
  funext i;fin_cases i <;> rfl

theorem called (w ell n a bound t N rowAt columnsAt dataAt buffer base dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    {B d groups:ℕ} {G:Layout (a.eval v) B} (L:TileMap G d groups) (s:Symbols B groups) (printed:Printed L s)
    (T:Word (a.eval v+1)) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g))
    (order:Fin (N.eval v)≃Cols L p g) (bits:Cols L p g→Bool)
    (z:AlgebraWord f (w.eval v) (ell.eval v)) (m:ℤ→Bool)
    (power:bound.eval v=2^(a.eval v)) (tv:t.eval v=T.val)
    (rowfit:rowAt.eval v+(a.eval v+1)≤buffer.eval v)
    (columnsfit:columnsAt.eval v+(columnsLengthT a N).eval v≤buffer.eval v)
    (datafit:dataAt.eval v+(NativeOriginalMatrix.payloadT w ell n).eval v≤buffer.eval v)
    (space:buffer.eval v+(sourceLengthT w ell n a N).eval v≤base.eval v)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤base.eval v)
    (row:view m (rowAt.eval v) (a.eval v+1)=(BitStream.low (a.eval v+1) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse)
    (columns:view m (columnsAt.eval v) ((columnsLengthT a N).eval v)=
      NativeMoment.indexFile (a.eval v+1) (N.eval v)
        (NativeMoment.natFile (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val))++
      NativeMoment.flagFile (N.eval v) (NativeMoment.boolFile (fun j=>bits (order j))))
    (data:view m (dataAt.eval v) ((NativeOriginalMatrix.payloadT w ell n).eval v)=
      PermissionJetInverseSource.file (ell.eval v) (array f hm degree z)
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)):
    let out:=rows 0 m ((call w ell n a bound t N rowAt columnsAt dataAt buffer base dest).rows v)
    (∀j:ℕ,j<buffer.eval v →
      (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
      rep f hm degree out (dest.eval v) (localVal L s T z p g i bits):=by
  let payload:=PermissionJetInverseSource.file (ell.eval v) (array f hm degree z)
    (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)
  let xs:=NativeMatrixRow.sourceFile (a.eval v) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val
    (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val) (fun j=>bits (order j)) payload
  let mid:=rows 0 m (NativeSourceTriple.code (a.eval v+1) ((columnsLengthT a N).eval v)
    ((NativeOriginalMatrix.payloadT w ell n).eval v) (rowAt.eval v) (columnsAt.eval v) (dataAt.eval v) (buffer.eval v))
  have ready:=NativeSourceTriple.value (a.eval v+1) ((columnsLengthT a N).eval v)
    ((NativeOriginalMatrix.payloadT w ell n).eval v) (rowAt.eval v) (columnsAt.eval v) (dataAt.eval v) (buffer.eval v)
    m rowfit columnsfit datafit
  have payloadLength:payload.length=ell.eval v*(r+1)*w.eval v+(r+1)*w.eval v:=by
    have actual:=(PermissionJetInverseSource.raw (ell.eval v) (array f hm degree z)
      (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)).1
    rw [actual]
    ring
  have length_:(sourceLengthT w ell n a N).eval v=xs.length:=by
    rw [source_length,nd]
    have rawlen:=(NativeMatrixRow.raw (a.eval v) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val
      (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val) (fun j=>bits (order j)) payload).1
    rw [rawlen,payloadLength,NativeMatrixRow.dataBase]
    ring
  have source:view mid (buffer.eval v) ((sourceLengthT w ell n a N).eval v)=xs:=
    ready.2.trans (by rw [row,columns,data];simp only [List.append_assoc];rfl)
  have target:rep f hm degree (rows 0 (NativeBinary.memory xs)
      (NativeMatrixRow.machineFamily.rows (Family.Window.args (parameters w ell n a bound t N) v)))
      ((NativeMatrixRow.accumulatorT w ell n a N).eval v) (localVal L s T z p g i bits):=by
    rw [parameters_value,power,tv,nd]
    have original:=NativeOriginalLocalRow.source_output f hm degree L s printed T p g i order bits z
    convert original using 1
    simp only [NativeMatrixRow.accumulatorT,NativeMatrixRow.dataBaseT,NativeMatrixRow.flagBaseT,
      NativeOriginalMatrix.payload_value,Term.plus,Term.times_value,Term.eval,Bin.eval,nd,
      NativeMatrixRow.accumulator,NativeMatrixRow.dataBase]
  have ran:=NativeFamilyJetCall.value NativeMatrixRow.machineFamily (parameters w ell n a bound t N)
    w ell n (sourceLengthT w ell n a N) buffer base (NativeMatrixRow.accumulatorT w ell n a N) dest
    v f hm degree nd mid xs (localVal L s T z p g i bits) length_ space source destfit target
  dsimp only
  rw [call]
  simp only [Family.rows,rows_append,NativeSourceTriple.printed,Term.plus,Term.eval,Bin.eval]
  exact ⟨fun j hj away=>(ran.1 j (by omega) away).trans (ready.1 j hj),ran.2⟩

#print axioms called
end Paper7.NativeLocalRow
