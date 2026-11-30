import Paper7.NativeBooleanArithmetic
import Paper7.FiniteThreshold
import Mathlib.Data.Nat.Size

/-! A signed public integer literal has a linear-size spelling inside
the very same physical seven-track instruction language. Its ordinary
compiler reads both the sign and every public magnitude bit. The macro
can occur between any two ordinary SSA blocks. -/
noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles.Literals
open NativeBoolean
def digitStep (b:Bool):List Op:=[.add 0 0,.constant b,.add 0 1]
def signStep (neg:Bool):List Op:=[.constant false,if neg then .sub 0 1 else .add 0 1]
def code (neg:Bool) (bits:List Bool):List Op:=[.constant false]++bits.flatMap digitStep++signStep neg
def numerals:List Bool→ℕ→ℕ
  | [],n=>n
  | b::bs,n=>numerals bs (2*n+b.toNat)
theorem eval_digits (bits:List Bool) (s:ℕ→ℤ) (n:ℕ) (init:s 0=(n:ℤ)):
    NativeBoolean.run (bits.flatMap digitStep) s 0=(numerals bits n:ℤ):=by
  induction bits generalizing n s with
  | nil=>exact init
  | cons b bs ih=>
    rw [List.flatMap_cons,run_append];apply ih
    change (bit b:ℤ)+(s 0+s 0)=((2*n+b.toNat:ℕ):ℤ)
    rw [init];cases b
    · change (0:ℤ)+((n:ℤ)+n)=((2*n+0:ℕ):ℤ)
      rw [Nat.add_zero,Nat.cast_mul,Nat.cast_ofNat,zero_add];ring
    · change (1:ℤ)+((n:ℤ)+n)=((2*n+1:ℕ):ℤ)
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one];ring
theorem signed (neg:Bool) (bits:List Bool) (s:ℕ→ℤ):
    NativeBoolean.run (code neg bits) s 0=(if neg then -(numerals bits 0:ℤ) else (numerals bits 0:ℤ)):=by
  let start:=step s (.constant false);let mid:=NativeBoolean.run (bits.flatMap digitStep) start
  have num:mid 0=(numerals bits 0:ℤ):=eval_digits bits start 0 rfl
  rw [code,run_append,run_append]
  cases neg
  · change 0+mid 0=_;rw [zero_add,num];rfl
  · change 0-mid 0=_;rw [zero_sub,num];rfl
theorem unchanged (neg:Bool) (bits:List Bool) (s:ℕ→ℤ) (j:ℕ):
    NativeBoolean.run (code neg bits) s ((code neg bits).length+j)=s j:=old_value ..
theorem gates (neg:Bool) (bits:List Bool):(code neg bits).length=3*bits.length+3:=by
  have len (xs:List Bool):(xs.flatMap digitStep).length=3*xs.length:=by
    induction xs with
    | nil=>rfl
    | cons b xs ih=>rw [List.flatMap_cons,List.length_append,List.length_cons,ih];change 3+3*xs.length=3*(xs.length+1);omega
  unfold code;rw [List.length_append,List.length_append,len];change 1+3*bits.length+2=3*bits.length+3;omega
theorem number_in {w:ℕ} (bits:Fin w→Bool) (n:ℕ):
    numerals (List.ofFn bits) n=2^w*n+FiniteThreshold.number bits:=by
  induction w generalizing n with
  | zero=>simp [List.ofFn_zero,numerals,FiniteThreshold.number]
  | succ w ih=>
    rw [List.ofFn_succ,numerals,ih,FiniteThreshold.number,pow_succ];cases h:bits 0 <;>simp only [Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,if_false,if_true] <;>ring
def literal (z:ℤ):Bool×List Bool:=(decide (z<0),List.ofFn (FiniteThreshold.digits z.natAbs.size z.natAbs))
theorem every_integer (z:ℤ) (s:ℕ→ℤ):
    NativeBoolean.run (code (literal z).1 (literal z).2) s 0=z ∧ (code (literal z).1 (literal z).2).length=3*z.natAbs.size+3:=by
  rw [signed,gates];unfold literal;rw [number_in,FiniteThreshold.number_digits _ _ (Nat.lt_size_self _),List.length_ofFn]
  simp only [mul_zero,zero_add,Int.natCast_natAbs];split
  next h=>rw [abs_of_neg (of_decide_eq_true h),neg_neg];constructor <;>first | rfl | trivial
  next h=>have hz:0≤z:=le_of_not_gt (fun hneg=>h (decide_eq_true hneg));rw [abs_of_nonneg hz];constructor <;>first | rfl | trivial
end Paper7.NativeValueOracle.IntegerFiles.Literals
#print axioms Paper7.NativeValueOracle.IntegerFiles.Literals.every_integer
