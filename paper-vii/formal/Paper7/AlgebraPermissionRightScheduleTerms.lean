import Paper7.AlgebraPermissionRightDyadicSelect
import Paper7.NativeBinaryIntegerCodec

/-! All public geometry counts are formed by binary square-and-multiply
from the single measured half-scale. The construction uses 17 binary
digits for the fixed power in the copy count. -/
namespace Paper7.PermissionRightScheduleTerms
open PermissionUniversalSchedule WordSimulation.MultiTape CounterCode.Stmt.Emitter
def powerBits (x:Term d):List Bool→Term d
  | []=>.constant 1
  | b::bs=>let a:=powerBits x bs;let t:=a.times a;if b then t.times x else t
theorem pow_bits (x:Term d) (bs:List Bool) (v:Fin d→ℕ):
    (powerBits x bs).eval v=x.eval v^(NativeJetBinaryPower.exponent bs.reverse):=by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    rw [List.reverse_cons,NativeJetBinaryPower.exponent_snoc,pow_add,pow_mul,show (x.eval v^2)^(NativeJetBinaryPower.exponent bs.reverse)=
      (x.eval v^(NativeJetBinaryPower.exponent bs.reverse))^2 by rw [←pow_mul,Nat.mul_comm,pow_mul]]
    cases b <;> simp [powerBits,Term.times_value,ih,pow_two]
def power (x:Term d) (e:ℕ):=powerBits x e.bits
theorem power_value (x:Term d) (e:ℕ) (v:Fin d→ℕ):(power x e).eval v=x.eval v^e:=by
  rw [power,pow_bits,←NativeJetBinaryPower.binary,NativeJetBinaryPower.binary_value]

def scale (u:Term d):=u.plus u
def length_ (u:Term d):=power (scale u) 2
def alphabet (u:Term d):=power (scale u) 12
def copies_ (u:Term d):=(((Term.constant 3).times u).times u).times (power (scale u) 131044)

theorem values (u:Term d) (v:Fin d→ℕ) (s h:ℕ) (fit:u.eval v=2^(depth s h-1)):
    (length_ u).eval v=2^(lengthExp s h) ∧ (alphabet u).eval v=64^(lengthExp s h) ∧
    (copies_ u).eval v=copies (lambda s h) (lengthExp s h)*4:=by
  let D:=depth s h;have good:0<D:=(sizes s h).1
  have add:D-1+1=D:=by omega
  have two:(scale u).eval v=2^D:=by change u.eval v+u.eval v=2^D;rw [fit,←add,pow_succ];change 2^(D-1)+2^(D-1)=2^(D-1)*2;omega
  have ex:lengthExp s h=2*D:=rfl
  constructor
  · rw [length_,power_value,two,←pow_mul,ex,Nat.mul_comm D]
  constructor
  · rw [alphabet,power_value,two,←pow_mul,ex,show (64:ℕ)=2^6 by decide,←pow_mul]
    congr 1;ring
  · have copies0:lambda s h=131072*D:=rfl
    have clear:(D-1)+(D-1)+D*131044=(131072*D-(13*(2*D)+4))+2:=by omega
    simp only [copies_,Term.times_value,Term.eval,power_value,two,fit,PermissionUniversalSchedule.copies,copies0,ex]
    rw [←pow_mul]
    change 3*2^(D-1)*2^(D-1)*2^(D*131044)=_
    rw [Nat.mul_assoc 3,←pow_add,Nat.mul_assoc 3,←pow_add,clear,pow_add]
    ring

#print axioms values
end Paper7.PermissionRightScheduleTerms
