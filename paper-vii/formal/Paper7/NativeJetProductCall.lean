import Paper7.NativeJetPowerCall
import Paper7.AlgebraPermissionJetProductOriginal

/-! Multiply two actual computed registers through a physically
assembled source. The complete multiplication table is generated
inside the cleared callee, and the result may overwrite either operand. -/
namespace Paper7.NativeJetProductCall
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell
  PermissionCompanionPolynomial PermissionCoordinateGrid Polynomial
open scoped Polynomial

def lengthT (w ell n:Term k):Term k:=
  let S:=NativeJetStore.sizeT w ell (n.plus (.constant 1))
  (S.plus S).plus (w.times (n.plus (.constant 1)))
def resultT (w ell n:Term k):Term k:=PermissionCoordinatePrinter.bankT w ell (n.plus (.constant 1))
def parameters (w ell n:Term k):Fin 3→Term k:=![w,ell,n]
@[irreducible] def call (w ell n leftAt rightAt coeffAt buffer base dest:Term k):Family k:=
  let S:=NativeJetStore.sizeT w ell (n.plus (.constant 1))
  .seq (NativeSourceTriple.codeT S S (w.times (n.plus (.constant 1))) leftAt rightAt coeffAt buffer)
    (NativeFamilyJetCall.code PermissionJetProductOriginal.machineFamily (parameters w ell n)
      w ell n (lengthT w ell n) buffer base (resultT w ell n) dest)

theorem length_value (w ell n:Term k) (v:Fin k→ℕ):
    (lengthT w ell n).eval v=NativeJetStore.size (w.eval v) (ell.eval v) (n.eval v+1)+
      NativeJetStore.size (w.eval v) (ell.eval v) (n.eval v+1)+w.eval v*(n.eval v+1):=by
  simp only [lengthT,NativeJetStore.sizeT,NativeJetStore.size,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem result_value (w ell n:Term k) (v:Fin k→ℕ):
    (resultT w ell n).eval v=bank (w.eval v) (ell.eval v) (n.eval v+1):=by
  simp only [resultT,PermissionCoordinatePrinter.bankT,Term.plus,Term.times_value,Term.eval,Bin.eval,bank]
theorem parameters_value (w ell n:Term k) (v:Fin k→ℕ):
    Family.Window.args (parameters w ell n) v=![w.eval v,ell.eval v,n.eval v]:=by
  funext i;fin_cases i <;> rfl

theorem called (w ell n leftAt rightAt coeffAt buffer base dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    (m:ℤ→Bool) (x y:AlgebraWord f (w.eval v) (ell.eval v))
    (leftfit:leftAt.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (rightfit:rightAt.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (coefffit:coeffAt.eval v+w.eval v*(r+1)≤buffer.eval v)
    (space:buffer.eval v+(lengthT w ell n).eval v≤base.eval v)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤base.eval v)
    (left_:rep f hm degree m (leftAt.eval v) x) (right_:rep f hm degree m (rightAt.eval v) y)
    (coefficients:view m (coeffAt.eval v) (w.eval v*(r+1))=
      words (w.eval v) (r+1) (fun i=>if hi:i<r+1 then
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) ⟨i,hi⟩ else 0)):
    let out:=rows 0 m ((call w ell n leftAt rightAt coeffAt buffer base dest).rows v)
    (∀j:ℕ,j<buffer.eval v →
      (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
      rep f hm degree out (dest.eval v) (x*y):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  let xs:=PermissionCompanionSource.file (ell.eval v) (array f hm degree x) (array f hm degree y)
    (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)
  let prep:=NativeSourceTriple.code S S (w.eval v*(r+1))
    (leftAt.eval v) (rightAt.eval v) (coeffAt.eval v) (buffer.eval v)
  let mid:=rows 0 m prep
  have leftData:=NativeJetArrayFile.represented f hm degree m (leftAt.eval v) x left_
  have rightData:=NativeJetArrayFile.represented f hm degree m (rightAt.eval v) y right_
  have prepared:=NativeSourceTriple.value S S (w.eval v*(r+1))
    (leftAt.eval v) (rightAt.eval v) (coeffAt.eval v) (buffer.eval v) m leftfit rightfit coefffit
  have len:(lengthT w ell n).eval v=xs.length:=by
    rw [length_value,nd]
    have rawlen:=(PermissionCompanionSource.raw (ell.eval v) (array f hm degree x) (array f hm degree y)
      (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)).1
    rw [rawlen,NativeJetStore.size]
    ring
  have source:view mid (buffer.eval v) ((lengthT w ell n).eval v)=xs:=by
    rw [length_value,nd]
    exact prepared.2.trans (by rw [leftData,rightData,coefficients,List.append_assoc];rfl)
  have target:rep f hm degree (rows 0 (NativeBinary.memory xs)
      (PermissionJetProductOriginal.machineFamily.rows (Family.Window.args (parameters w ell n) v)))
      ((resultT w ell n).eval v) (x*y):=by
    rw [parameters_value,result_value,nd,PermissionJetProductOriginal.machineFamily,PermissionJetProductOriginal.emitted]
    exact (PermissionJetProductOriginal.output f hm degree x y).2
  have ran:=NativeFamilyJetCall.value PermissionJetProductOriginal.machineFamily (parameters w ell n)
    w ell n (lengthT w ell n) buffer base (resultT w ell n) dest v f hm degree nd mid xs
    (x*y) len space source destfit target
  dsimp only
  rw [call]
  simp only [Family.rows,rows_append,NativeSourceTriple.printed,NativeJetStore.sizeT,
    Term.times_value,Term.plus,Term.eval,Bin.eval,nd]
  refine ⟨?_,ran.2⟩
  intro j hj away
  exact (ran.1 j (by omega) away).trans (prepared.1 j hj)

#print axioms called
end Paper7.NativeJetProductCall
