import Paper7.NativeIntegerCRTCentered
import IntegerWeightCode

/-! Computable signed radix recovery by centered remainder and exact
integer quotient. The proof covers negative encoded integers. -/
namespace Paper7.NativeSignedRadix
open NativeComplexity.IntegerWeightCode

def digit (base:ℕ) (z:ℤ):ℤ:=NativeIntegerCRT.centered base (z:ZMod base).val
def tail (base:ℕ) (z:ℤ):ℤ:=(z-digit base z)/(base:ℤ)
def decode (base:ℕ):ℕ→ℤ→List ℤ
  | 0,_=>[]
  | n+1,z=>digit base z::decode base n (tail base z)

theorem centered_step (base:ℕ) (positive:0<base) (x y:ℤ) (bound:2*x.natAbs<base):
    digit base (x+(base:ℤ)*y)=x ∧ tail base (x+(base:ℤ)*y)=y:=by
  letI:NeZero base:=⟨Nat.ne_of_gt positive⟩
  have zero:((x-(((x+(base:ℤ)*y:ℤ):ZMod base).val:ℤ):ℤ):ZMod base)=0:=by
    rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    simp
  have first_:digit base (x+(base:ℤ)*y)=x:=
    NativeIntegerCRT.centered_unique base _ x (ZMod.val_lt _) bound
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ base).mp zero)
  refine ⟨first_,?_⟩
  rw [tail,first_,show x+(base:ℤ)*y-x=(base:ℤ)*y by ring]
  exact Int.mul_ediv_cancel_left y (by exact_mod_cast Nat.ne_of_gt positive)

theorem recovered (base:ℕ) (positive:0<base) (xs:List ℤ)
    (bounds:∀x∈xs,2*x.natAbs<base):
    decode base xs.length (evalDigits (base:ℤ) xs)=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have one:=centered_step base positive x (evalDigits (base:ℤ) xs) (bounds x (by simp))
    simp only [List.length_cons,evalDigits,decode,one.1,one.2]
    rw [ih (fun a ha=>bounds a (List.mem_cons_of_mem x ha))]

theorem balanced_iff (base:ℕ) (x:ℤ):Balanced (base:ℤ) x ↔ 2*x.natAbs<base:=by
  rw [Balanced]
  have absolute:(x.natAbs:ℤ)=|x|:=Int.natCast_natAbs x
  have abs_bound:(2:ℤ)*(x.natAbs:ℤ)<(base:ℤ) ↔ -(base:ℤ)<2*x ∧ 2*x<(base:ℤ):=by
    rw [absolute]
    by_cases pos:0≤x
    · rw [abs_of_nonneg pos];omega
    · rw [abs_of_neg (by omega)];omega
  exact abs_bound.symm.trans (by constructor <;> intro h <;> exact_mod_cast h)

end Paper7.NativeSignedRadix
#print axioms Paper7.NativeSignedRadix.recovered
