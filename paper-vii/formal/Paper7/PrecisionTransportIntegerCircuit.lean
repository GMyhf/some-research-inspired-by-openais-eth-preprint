import Paper7.NativeBooleanLiterals
import Paper7.NativeBooleanOriginalInputs
import Paper7.NativePrimeAddressCodec
import Paper7.NativeBooleanRawEvaluation

/-! Every gate on the private literals has its exact integer value. A
bounded ordinary observer recovers the declared output by reducing the
integer circuit homomorphically. This includes circuits with very large
intermediate integers. -/
noncomputable section
namespace Paper7.NativeValueOracle.CircuitInteger
open NativeBoolean NativeBinary FinitePrecision
variable {A R:Type} [Ring A] [Ring R] (f:A→+*R)
theorem gate (v:ℕ→A) (op:Op):f (op.value v)=op.value (f∘v):=by
  cases op with
  | constant b=>cases b <;>simp [Op.value,bit]
  | add x y=>exact map_add ..
  | sub x y=>exact map_sub ..
  | mul x y=>exact map_mul ..
theorem state (ops:List Op) (s:ℕ→A):f∘NativeBoolean.run ops s=NativeBoolean.run ops (f∘s):=by
  induction ops generalizing s with
  | nil=>rfl
  | cons op ops ih=>
    change f∘NativeBoolean.run ops (step s op)=NativeBoolean.run ops (step (f∘s) op)
    rw [ih];congr 1;funext i;cases i with
    | zero=>exact gate f s op
    | succ i=>rfl
theorem inputs (n:ℕ) (x:Fin n→Bool):f∘NativeBoolean.initial (R:=A) (inputPorts n) x=NativeBoolean.initial (R:=R) (inputPorts n) x:=by
  funext i;change f (NativeBoolean.initial (inputPorts n) x i)=_
  unfold NativeBoolean.initial;cases h:(inputPorts n)[i/18]? with
  | none=>exact map_zero f
  | some j=>cases b:x j <;>simp [bit]
def integer (D:Description) (x:Fin D.inputs→Bool):ℤ:=NativeBoolean.run D.body (NativeBoolean.initial (inputPorts D.inputs) x) 0
theorem observe (D:Description) (x:Fin D.inputs→Bool):
    (integer D x:Word D.precision)=NativeBoolean.run D.body (NativeBoolean.initial (inputPorts D.inputs) x) 0:=by
  let f:=Int.castRingHom (Word D.precision)
  have val:=state f D.body (NativeBoolean.initial (inputPorts D.inputs) x)
  rw [inputs f] at val;exact congrFun val 0
theorem printed (D:Description) (x:Fin D.inputs→Bool) (digits_:Fin D.precision→Bool)
    (source:integer D x=(FiniteThreshold.number digits_:ℕ)):
    (encode D.precision (NativeBoolean.run D.body (NativeBoolean.initial (R:=Word D.precision) (inputPorts D.inputs) x) 0)).reverse=List.ofFn digits_:=by
  rw [←observe,source,Int.cast_natCast,encode_cast]
  exact (Paper7.NativeRationalPrimeStar.address_word _).symm
end Paper7.NativeValueOracle.CircuitInteger
#print axioms Paper7.NativeValueOracle.CircuitInteger.observe
