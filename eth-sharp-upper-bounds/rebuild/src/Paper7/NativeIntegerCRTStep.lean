import Paper7.NativePrimeLogarithm
import Mathlib.Data.Nat.ChineseRemainder

/-! A CRT merge searches only the small prime for the inverse and
multiplier. The accumulated modulus and representative remain binary
integers; the arithmetic identity does not enumerate their magnitudes. -/
namespace Paper7.NativeIntegerCRT

def inverse (q a:ℕ):ℕ:=((List.range q).find? (fun b=>decide (a*b%q=1))).getD 0

theorem inverse_exists (q a:ℕ) (prime:q.Prime) (unit_:a%q≠0):∃b<q,a*b%q=1:=by
  letI:Fact q.Prime:=⟨prime⟩
  have nonzero:(a:ZMod q)≠0:=by
    intro h;have v:=congrArg ZMod.val h
    rw [ZMod.val_natCast,ZMod.val_zero] at v;exact unit_ v
  let b:ℕ:=((a:ZMod q)⁻¹).val
  refine ⟨b,ZMod.val_lt _,?_⟩
  have exact_:(a*b:ZMod q)=1:=by
    change (a:ZMod q)*(b:ZMod q)=1
    rw [show (b:ZMod q)=(a:ZMod q)⁻¹ from ZMod.natCast_zmod_val _]
    exact mul_inv_cancel₀ nonzero
  have hv:=congrArg ZMod.val exact_
  rw [←Nat.cast_mul,ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt prime.one_lt] at hv
  exact hv

theorem inverse_ok (q a:ℕ) (prime:q.Prime) (unit_:a%q≠0):
    inverse q a<q ∧ a*inverse q a%q=1:=by
  obtain ⟨b,bq,eq⟩:=inverse_exists q a prime unit_
  have nonempty:((List.range q).find? (fun b=>decide (a*b%q=1))).isSome:=
    List.find?_isSome.mpr ⟨b,List.mem_range.mpr bq,by simp [eq]⟩
  cases h:(List.range q).find? (fun b=>decide (a*b%q=1)) with
  | none=>simp [h] at nonempty
  | some c=>
    have good:=List.find?_some h
    have member:=List.mem_of_find?_eq_some h
    simpa only [inverse,h,Option.getD_some] using
      And.intro (List.mem_range.mp member) (of_decide_eq_true good)

def multiplier (m x r q:ℕ):ℕ:=((r+q-x%q)*inverse q (m%q))%q
def merge (m x r q:ℕ):ℕ:=x+m*multiplier m x r q

theorem merge_small (m x r q:ℕ) (prime:q.Prime) (small:x<m):merge m x r q<m*q:=by
  have bound:multiplier m x r q<q:=Nat.mod_lt _ prime.pos
  have h:=Nat.mul_le_mul_left m bound
  rw [Nat.mul_succ] at h
  unfold merge;omega

theorem merge_old (m x r q:ℕ):merge m x r q%m=x%m:=by
  simp only [merge,Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

theorem merge_new (m x r q:ℕ) (prime:q.Prime) (unit_:m%q≠0) (bound:r<q):
    merge m x r q%q=r:=by
  letI:Fact q.Prime:=⟨prime⟩
  have inv: (m:ZMod q)*(inverse q (m%q):ZMod q)=1:=by
    have h: (m%q)*inverse q (m%q)%q=1:=(inverse_ok q (m%q) prime (by simpa only [Nat.mod_mod] using unit_)).2
    have c:=congrArg (fun n:ℕ=>(n:ZMod q)) h
    simpa only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_one] using c
  have safe:x%q≤r+q:=by have:=Nat.mod_lt x prime.pos;omega
  have chosen:(multiplier m x r q:ZMod q)=((r:ZMod q)-(x:ZMod q))*(inverse q (m%q):ZMod q):=by
    rw [multiplier,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sub safe,Nat.cast_add,
      ZMod.natCast_self,add_zero,ZMod.natCast_mod]
  have eq:(merge m x r q:ZMod q)=(r:ZMod q):=by
    rw [merge,Nat.cast_add,Nat.cast_mul,chosen]
    calc
      (x:ZMod q)+(m:ZMod q)*(((r:ZMod q)-(x:ZMod q))*(inverse q (m%q):ZMod q))=
        (x:ZMod q)+((r:ZMod q)-(x:ZMod q))*((m:ZMod q)*(inverse q (m%q):ZMod q)):=by ring
      _=(r:ZMod q):=by rw [inv,mul_one];ring
  have h:=congrArg ZMod.val eq
  rw [ZMod.val_natCast,ZMod.val_cast_of_lt bound] at h
  exact h

end Paper7.NativeIntegerCRT
#print axioms Paper7.NativeIntegerCRT.inverse_ok
#print axioms Paper7.NativeIntegerCRT.merge_new
