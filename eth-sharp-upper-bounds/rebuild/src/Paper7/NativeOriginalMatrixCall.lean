import Paper7.NativeOriginalMatrixProgram
import Paper7.NativeFamilyJetCall
import Paper7.NativeSourceTriple

/-! A reusable original matrix-entry call assembles its source from
real row-slot, column-slot and creation-ring bytes in the caller's
memory, clears its own workspace and writes one complete ring value. -/
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
namespace Paper7.NativeOriginalMatrix
open NativeBinary NativeCauchy NativePackets NativeCauchyMachine
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def payloadT (w ell n:Term k):Term k:=
  let e:=n.plus (.constant 1)
  w.times ((ell.times e).plus e)
def sourceLengthT (w ell n a:Term k):Term k:=(prefixT a).plus (payloadT w ell n)
def params (w ell n a L t:Term k):Fin 6→Term k:=![w,ell,n,a,L,t]
@[irreducible] def call (w ell n a L t rowAt colAt dataAt buffer base dest:Term k):Family k:=
  .seq (NativeSourceTriple.codeT (a.plus (.constant 1)) (a.plus (.constant 1)) (payloadT w ell n)
    rowAt colAt dataAt buffer)
    (NativeFamilyJetCall.code family (params w ell n a L t) w ell n (sourceLengthT w ell n a)
      buffer base (shiftedResultT w ell n (prefixT a)) dest)

theorem payload_value (w ell n:Term k) (v:Fin k→ℕ):
    (payloadT w ell n).eval v=w.eval v*(ell.eval v*(n.eval v+1)+(n.eval v+1)):=by
  simp only [payloadT,Term.times_value,Term.plus,Term.eval,Bin.eval]
theorem source_length (w ell n a:Term k) (v:Fin k→ℕ):
    (sourceLengthT w ell n a).eval v=2*(a.eval v+1)+w.eval v*(ell.eval v*(n.eval v+1)+(n.eval v+1)):=by
  simp only [sourceLengthT,Term.plus,Term.eval,Bin.eval,prefixT,Term.times_value,payload_value]
theorem params_value (w ell n a L t:Term k) (v:Fin k→ℕ):
    Family.Window.args (params w ell n a L t) v=![w.eval v,ell.eval v,n.eval v,a.eval v,L.eval v,t.eval v]:=by
  funext i
  fin_cases i <;> rfl

theorem called (w ell n a L t rowAt colAt dataAt buffer base dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    {B:ℕ} (G:Layout (a.eval v) B) (T:Word (a.eval v+1)) (p:Fin B)
    (i:Fin (G.rows p)) (j:Fin (G.cols p)) (z:AlgebraWord f (w.eval v) (ell.eval v)) (m:ℤ→Bool)
    (power:L.eval v=2^(a.eval v)) (tv:t.eval v=T.val)
    (rowfit:rowAt.eval v+(a.eval v+1)≤buffer.eval v)
    (colfit:colAt.eval v+(a.eval v+1)≤buffer.eval v)
    (datafit:dataAt.eval v+(payloadT w ell n).eval v≤buffer.eval v)
    (space:buffer.eval v+(sourceLengthT w ell n a).eval v≤base.eval v)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤base.eval v)
    (row:view m (rowAt.eval v) (a.eval v+1)=(BitStream.low (a.eval v+1) (G.rowSlot p i).val []).reverse)
    (col:view m (colAt.eval v) (a.eval v+1)=(BitStream.low (a.eval v+1) (G.colSlot p j).val []).reverse)
    (data:view m (dataAt.eval v) ((payloadT w ell n).eval v)=
      PermissionJetInverseSource.file (ell.eval v) (array f hm degree z)
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)):
    let out:=rows 0 m ((call w ell n a L t rowAt colAt dataAt buffer base dest).rows v)
    (∀q:ℕ,q<buffer.eval v →
      (q<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤q) → out q=m q) ∧
      rep f hm degree out (dest.eval v) (weights G T z p i j):=by
  let h:=a.eval v+1
  let bs:=fields (a.eval v) (G.rowSlot p i).val (G.colSlot p j).val
  let xs:=NativeJetBinaryPower.sourceFile (ell.eval v) (array f hm degree z)
    (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) bs
  let prep:=NativeSourceTriple.code h h ((payloadT w ell n).eval v)
    (rowAt.eval v) (colAt.eval v) (dataAt.eval v) (buffer.eval v)
  let mid:=rows 0 m prep
  have prepared:=NativeSourceTriple.value h h ((payloadT w ell n).eval v)
    (rowAt.eval v) (colAt.eval v) (dataAt.eval v) (buffer.eval v) m rowfit colfit datafit
  have xslen:(sourceLengthT w ell n a).eval v=xs.length:=by
    rw [source_length,nd]
    have rawlen:=(NativeJetBinaryPower.raw (ell.eval v) (array f hm degree z)
      (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) bs).1
    rw [rawlen]
    simp only [bs,fields,List.length_append,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
    omega
  have assembled:view mid (buffer.eval v) ((sourceLengthT w ell n a).eval v)=xs:=by
    have length_:(sourceLengthT w ell n a).eval v=h+h+(payloadT w ell n).eval v:=by
      simp only [sourceLengthT,Term.plus,Term.eval,Bin.eval,prefixT,Term.times_value,h]
      omega
    rw [length_]
    exact prepared.2.trans (by rw [row,col,data];rfl)
  have canonical:=source_output f hm degree G T p i j z
  dsimp only at canonical
  have target:rep f hm degree (rows 0 (NativeBinary.memory xs)
      (family.rows (Family.Window.args (params w ell n a L t) v)))
      ((shiftedResultT w ell n (prefixT a)).eval v) (weights G T z p i j):=by
    rw [params_value,power,tv,nd,shifted_result]
    simp only [prefixT,Term.times_value,Term.plus,Term.eval,Bin.eval,nd]
    exact canonical
  have ran:=NativeFamilyJetCall.value family (params w ell n a L t) w ell n
    (sourceLengthT w ell n a) buffer base (shiftedResultT w ell n (prefixT a)) dest
    v f hm degree nd mid xs (weights G T z p i j) xslen space assembled destfit target
  dsimp only
  rw [call]
  simp only [Family.rows,rows_append,NativeSourceTriple.printed,Term.plus,Term.eval,Bin.eval]
  refine ⟨?_,ran.2⟩
  intro q hq away
  exact (ran.1 q (by omega) away).trans (prepared.1 q hq)

#print axioms called
end Paper7.NativeOriginalMatrix
