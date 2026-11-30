import Paper7.AlgebraPermissionUniversalDigits
import Paper7.AlgebraPermissionUniversalDecode

/-! The big-endian signed Horner calculation on the original returned
residue word recovers its centered representative divided by 2^k,
then reduced by the independent public composite modulus. -/
namespace Paper7.PermissionUniversalSignedDigits
open PermissionUniversalDigits FinitePrecision

def incoming (u k n j:ℕ):Bool:=u.testBit (k+n-1-j)

theorem next (u t:ℕ):u/2^t=2*(u/2^(t+1))+(u.testBit t).toNat:=by
  rw [pow_succ,←Nat.div_div_eq_div_mul,Nat.testBit_eq_decide_div_mod_eq]
  have h:=Nat.mod_add_div (u/2^t) 2
  have lim:=Nat.mod_lt (u/2^t) (by decide : 0<2)
  by_cases eq:u/2^t%2=1 <;> simp [eq] <;> omega

theorem unsigned (u k n:ℕ) (j:ℕ) (hj:j≤n):
    digitsValue (incoming u k n) (u/2^(k+n)) j=u/2^(k+n-j):=by
  induction j with
  | zero=>simp [digitsValue]
  | succ j ih=>
    rw [digitsValue,ih (by omega)]
    have eq:k+n-(j+1)+1=k+n-j:=by omega
    have bit:k+n-1-j=k+n-(j+1):=by omega
    unfold incoming;rw [bit,←eq]
    exact (next _ _).symm

theorem affine (bit:ℕ→Bool) (x y n:ℕ):
    (digitsValue bit x n:ℤ)=digitsValue bit y n+(2:ℤ)^n*((x:ℤ)-y):=by
  induction n with
  | zero=>simp [digitsValue]
  | succ n ih=>simp only [digitsValue,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ];rw [ih];ring

theorem top (u t:ℕ) (hu:u<2^(t+1)):u/2^t=(u.testBit t).toNat:=by
  rw [next,Nat.div_eq_of_lt hu];omega

def start (q:ℕ) (sign:Bool):ℕ:=if sign then q-1 else 0

theorem reduced (u k n q:ℕ) (hu:u<2^(k+n+1)) (hq:0<q):
    ((digitsValue (incoming u k n) (start q (u.testBit (k+n))) n%q:ℕ):ℤ)=
      (((u/2^k:ℕ):ℤ)-(if u.testBit (k+n) then (2:ℤ)^(n+1) else 0))%(q:ℤ):=by
  have a:=affine (incoming u k n) (start q (u.testBit (k+n))) (u/2^(k+n)) n
  rw [unsigned _ _ _ _ le_rfl,Nat.add_sub_cancel,top _ _ hu] at a
  rw [Int.natCast_mod,a]
  cases sign:u.testBit (k+n)
  · simp [start]
  · simp only [start,if_true,Bool.toNat_true,Nat.cast_one,Nat.cast_sub (by omega : 1≤q)]
    rw [show ((u/2^k:ℕ):ℤ)+(2:ℤ)^n*((q-1)-1)=((u/2^k:ℕ):ℤ)-2^(n+1)+(q:ℤ)*2^n by rw [pow_succ];ring,Int.add_mul_emod_self_left]

theorem center (k n q:ℕ) (w:Word (k+n+1)) (hq:0<q) (strict:w.val≠2^(k+n)):
    ((digitsValue (incoming w.val k n) (start q (w.val.testBit (k+n))) n%q:ℕ):ℤ)=
      (w.valMinAbs/(2:ℤ)^k)%(q:ℤ):=by
  rw [reduced _ _ _ _ w.val_lt hq,ZMod.valMinAbs_def_pos]
  have half:2^(k+n+1)/2=2^(k+n):=by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]
  rw [half]
  by_cases low:w.val<2^(k+n)
  · rw [Nat.testBit_lt_two_pow low,if_pos low.le];simp
  · have high:2^(k+n)<w.val:=by omega
    have lead:=top _ _ w.val_lt
    have yes:w.val.testBit (k+n)=true:=by
      cases h:w.val.testBit (k+n)
      · rw [h] at lead
        have pos:0<w.val/2^(k+n):=Nat.div_pos (by omega) (Nat.two_pow_pos _)
        simp at lead;omega
      · rfl
    rw [yes,if_neg (by omega : ¬w.val≤2^(k+n))]
    simp only [if_true,Nat.cast_pow,Nat.cast_ofNat]
    have factor:(2:ℤ)^(k+n+1)=(2:ℤ)^k*2^(n+1):=by rw [←pow_add];congr 1
    rw [factor,Int.sub_mul_ediv_left _ _ (by positivity)]
    norm_cast

#print axioms unsigned
#print axioms reduced
#print axioms center
end Paper7.PermissionUniversalSignedDigits
