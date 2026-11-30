import Paper7.NativePhysicalStreamBytes
import Paper7.NativeBinaryWords

/-! Each bit of a signed difference of bounded natural coordinates
is emitted in little-endian two's complement, with high sign bits.
The bit mask is located in the computed bounded powers table. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Mesh
open FinitePrecision NativeBinary NativePhysicalSlots.File NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField
attribute [local instance] Classical.propDecidable

def digit (x y i:ℕ):Bool:=if x<y then !(y-1-x).testBit i else (x-y).testBit i
def selectedBits (w:ℕ) (f:ℕ→Bool):List Bool:=(List.range w).flatMap (fun i=>[f i])

theorem signed_digits (x y w:ℕ) (room:y≤2^w):
    selectedBits w (digit x y)=encode w (((x:ℤ)-(y:ℤ):ℤ):Word w):=by
  by_cases neg:x<y
  · let z:=y-1-x
    have zfit:z<2^w:=by dsimp [z];omega
    have balance:2^w-(z+1)+y=2^w+x:=by dsimp [z];omega
    have cast_:((2^w-(z+1):ℕ):Word w)=((x:ℤ)-(y:ℤ):ℤ):=by
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      apply eq_sub_iff_add_eq.mpr
      rw [←Nat.cast_add,balance,Nat.cast_add,ZMod.natCast_self,zero_add]
    rw [←cast_,encode_cast,low_digits,selectedBits,flatten_range]
    apply congrArg List.ofFn;funext i
    rw [digit,if_pos neg,Nat.testBit_two_pow_sub_succ zfit,decide_eq_true i.isLt,Bool.true_and]
  · have coe:((x-y:ℕ):ℤ)=(x:ℤ)-(y:ℤ):=Int.natCast_sub (Nat.le_of_not_gt neg)
    rw [←coe,Int.cast_natCast,encode_cast,low_digits,selectedBits,flatten_range]
    apply congrArg List.ofFn;funext i;exact if_neg neg

def signedTest (b U x y i:Term k):Rel k:=.or
  (.and (.pure_ (less x y)) (.not (magnitudeBit b U i ((y.minus (.constant 1)).minus x))))
  (.and (.not (.pure_ (less x y))) (magnitudeBit b U i (x.minus y)))

theorem selected_bit (b U x y i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (b.eval v) (U.eval v) C) (xi:x.eval v≤U.eval v) (yi:y.eval v≤U.eval v) (ii:i.eval v≤U.eval v):
    (signedTest b U x y i).holds v m C ↔digit (x.eval v) (y.eval v) (i.eval v)=true:=by
  let X:=x.eval v;let Y:=y.eval v;let I:=i.eval v
  have n:=at_magnitude b U i ((y.minus (.constant 1)).minus x) v m C grid ii
    (show Y-1-X≤U.eval v from (Nat.sub_le ..).trans ((Nat.sub_le ..).trans yi))
  have p:=at_magnitude b U i (x.minus y) v m C grid ii ((Nat.sub_le ..).trans xi)
  change ((less x y).holds v ∧ ¬_ ∨ ¬(less x y).holds v ∧ _) ↔ digit X Y I=true
  rw [less_,n,p,digit]
  change (X<Y ∧ ¬(Y-1-X).testBit I=true ∨ ¬X<Y ∧ (X-Y).testBit I=true) ↔ _
  by_cases small:X<Y <;>simp [small]

def signedWord (b U w x y:Term k):Plan k:=times w (put (signedTest b.up U.up x.up y.up index))

theorem signed_word (b U w x y:Term k) (N:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (b.eval v) (U.eval v) C) (wx:w.eval v≤N) (ww:w.eval v≤U.eval v)
    (xi:x.eval v≤U.eval v) (yi:y.eval v≤U.eval v) (fit:y.eval v≤2^w.eval v):
    text_ N m C (signedWord b U w x y) v=encode (w.eval v) (((x.eval v:ℤ)-(y.eval v:ℤ):ℤ):Word (w.eval v)):=by
  rw [←signed_digits _ _ _ fit,signedWord,repeat_ _ _ _ _ _ _ wx,selectedBits]
  apply List.flatMap_congr;intro j hj;rw [one_];congr 1
  have h:=selected_bit b.up U.up x.up y.up index (extend v j) m C
  simp only [Term.lifted,index_value] at h
  exact determined _ _ (h grid xi yi ((List.mem_range.mp hj).le.trans ww))
end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.signed_word
