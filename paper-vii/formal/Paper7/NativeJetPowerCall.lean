import Paper7.NativeJetBinaryOutput
import Paper7.NativeFamilyJetCall
import Paper7.NativeSourceTriple
import Paper7.NativeJetArrayFile

/-! A repeated powering call reads the actual binary exponent, the
entire already computed operand and original monic coefficients.
No operand array or multiplication table is externally supplied. -/
namespace Paper7.NativeJetPowerCall
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell
  PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def lengthT (w ell n h:Term k):Term k:=
  (h.plus (NativeJetStore.sizeT w ell (n.plus (.constant 1)))).plus (w.times (n.plus (.constant 1)))
def resultT (w ell n h:Term k):Term k:=
  NativeJetBinaryPower.posT w ell (n.plus (.constant 1))
    (NativeJetBinaryPower.unitT w ell (n.plus (.constant 1)) h) h
def parameters (w ell n h:Term k):Fin 4→Term k:=![w,ell,n,h]
@[irreducible] def call (w ell n h exponentAt operandAt coeffAt buffer base dest:Term k):Family k:=
  .seq (NativeSourceTriple.codeT h (NativeJetStore.sizeT w ell (n.plus (.constant 1)))
    (w.times (n.plus (.constant 1))) exponentAt operandAt coeffAt buffer)
    (NativeFamilyJetCall.code NativeJetBinaryPower.machineFamily (parameters w ell n h)
      w ell n (lengthT w ell n h) buffer base (resultT w ell n h) dest)

theorem length_value (w ell n h:Term k) (v:Fin k→ℕ):
    (lengthT w ell n h).eval v=h.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n.eval v+1)+w.eval v*(n.eval v+1):=by
  simp only [lengthT,NativeJetStore.sizeT,NativeJetStore.size,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem result_value (w ell n h:Term k) (v:Fin k→ℕ):
    (resultT w ell n h).eval v=NativeJetBinaryPower.pos (w.eval v) (ell.eval v) (n.eval v+1)
      (NativeJetBinaryPower.unitBase (w.eval v) (ell.eval v) (n.eval v+1) (h.eval v)) (h.eval v):=by
  simp only [resultT,NativeJetBinaryPower.posT,NativeJetBinaryPower.unitT,NativeJetBinaryPower.zeroT,
    NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,
    NativeJetBinaryPower.pos,NativeJetBinaryPower.unitBase,NativeJetBinaryPower.zeroBase,
    NativeJetBinaryPower.tableBase,NativeJetBinaryPower.size]
theorem parameters_value (w ell n h:Term k) (v:Fin k→ℕ):
    Family.Window.args (parameters w ell n h) v=![w.eval v,ell.eval v,n.eval v,h.eval v]:=by
  funext i;fin_cases i <;> rfl

theorem called (w ell n h exponentAt operandAt coeffAt buffer base dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    (m:ℤ→Bool) (x:AlgebraWord f (w.eval v) (ell.eval v)) (bs:List Bool) (hlen:h.eval v=bs.length)
    (expfit:exponentAt.eval v+h.eval v≤buffer.eval v)
    (argfit:operandAt.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (coefffit:coeffAt.eval v+w.eval v*(r+1)≤buffer.eval v)
    (space:buffer.eval v+(lengthT w ell n h).eval v≤base.eval v)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤base.eval v)
    (raw:view m (exponentAt.eval v) (h.eval v)=bs)
    (operand:rep f hm degree m (operandAt.eval v) x)
    (coefficients:view m (coeffAt.eval v) (w.eval v*(r+1))=
      words (w.eval v) (r+1) (fun i=>if hi:i<r+1 then
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) ⟨i,hi⟩ else 0)):
    let out:=rows 0 m ((call w ell n h exponentAt operandAt coeffAt buffer base dest).rows v)
    (∀j:ℕ,j<buffer.eval v →
      (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
      rep f hm degree out (dest.eval v) (x^NativeJetBinaryPower.exponent bs):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  let xs:=NativeJetBinaryPower.sourceFile (ell.eval v) (array f hm degree x)
    (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) bs
  let prep:=NativeSourceTriple.code (h.eval v) S (w.eval v*(r+1))
    (exponentAt.eval v) (operandAt.eval v) (coeffAt.eval v) (buffer.eval v)
  let mid:=rows 0 m prep
  have array_:=NativeJetArrayFile.represented f hm degree m (operandAt.eval v) x operand
  have prepared:=NativeSourceTriple.value (h.eval v) S (w.eval v*(r+1))
    (exponentAt.eval v) (operandAt.eval v) (coeffAt.eval v) (buffer.eval v) m expfit argfit coefffit
  have len:(lengthT w ell n h).eval v=xs.length:=by
    rw [length_value,nd,hlen]
    have rawlen:=(NativeJetBinaryPower.raw (ell.eval v) (array f hm degree x)
      (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) bs).1
    rw [rawlen,NativeJetStore.size]
    ring
  have source:view mid (buffer.eval v) ((lengthT w ell n h).eval v)=xs:=by
    rw [length_value,nd]
    exact prepared.2.trans (by rw [raw,array_,coefficients,List.append_assoc];rfl)
  have canonical:=NativeJetBinaryPower.output f hm degree x bs
  have target:rep f hm degree (rows 0 (NativeBinary.memory xs)
      (NativeJetBinaryPower.machineFamily.rows (Family.Window.args (parameters w ell n h) v)))
      ((resultT w ell n h).eval v) (x^NativeJetBinaryPower.exponent bs):=by
    rw [parameters_value,result_value,nd,hlen]
    exact canonical
  have ran:=NativeFamilyJetCall.value NativeJetBinaryPower.machineFamily (parameters w ell n h)
    w ell n (lengthT w ell n h) buffer base (resultT w ell n h) dest v f hm degree nd mid xs
    (x^NativeJetBinaryPower.exponent bs) len space source destfit target
  dsimp only
  rw [call]
  simp only [Family.rows,rows_append,NativeSourceTriple.printed,NativeJetStore.sizeT,
    Term.times_value,Term.plus,Term.eval,Bin.eval,nd]
  refine ⟨?_,ran.2⟩
  intro j hj away
  exact (ran.1 j (by omega) away).trans (prepared.1 j hj)

#print axioms called
end Paper7.NativeJetPowerCall
