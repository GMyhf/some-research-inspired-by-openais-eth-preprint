import Paper7.NativeWordOddInverse
import Mathlib.Data.Nat.Factorization.Basic

namespace Paper7.NativeRationalHalving

def step (z:ℕ×ℕ):ℕ×ℕ:=if z.1.testBit 0 then z else (z.1/2,z.2/2)

theorem step_odd (o p:ℕ) (odd_:Odd o):step (o,p)=(o,p):=by
  simp only [step,Nat.testBit_zero,Nat.odd_iff.mp odd_,decide_true,if_true]

theorem step_even (t b o:ℕ):step (2^(t+1)*o,2^(b+1))=(2^t*o,2^b):=by
  have first:2^(t+1)*o=(2^t*o)*2:=by rw [pow_succ];ring
  rw [step,first]
  simp only [Nat.testBit_zero,Nat.mul_mod_left,zero_ne_one,decide_false,Bool.false_eq_true,if_false,
    Nat.mul_div_left _ (by decide:0<2),pow_succ]

theorem bounded (z:ℕ×ℕ): (step z).1≤z.1 ∧ (step z).2≤z.2:=by
  unfold step
  split
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨Nat.div_le_self _ _,Nat.div_le_self _ _⟩

theorem iterated_bound (n:ℕ) (z:ℕ×ℕ):((step^[n]) z).1≤z.1 ∧ ((step^[n]) z).2≤z.2:=by
  induction n with
  | zero=>exact ⟨le_rfl,le_rfl⟩
  | succ n ih=>
    rw [Function.iterate_succ_apply']
    have h:=bounded ((step^[n]) z)
    exact ⟨h.1.trans ih.1,h.2.trans ih.2⟩

theorem exact_shifts (t extra o:ℕ):
    (step^[t]) (2^t*o,2^(t+extra))=(o,2^extra):=by
  induction t with
  | zero=>simp only [Function.iterate_zero,Function.id_def,pow_zero,one_mul,Nat.zero_add]
  | succ t ih=>
    rw [Function.iterate_succ_apply]
    have exponent:t+1+extra=t+extra+1:=by omega
    rw [exponent,step_even]
    exact ih

theorem after_bound (b t o:ℕ) (odd_:Odd o) (within:t≤b):
    (step^[b]) (2^t*o,2^b)=(o,2^(b-t)):=by
  have decomp:t+(b-t)=b:=Nat.add_sub_of_le within
  have core:=exact_shifts t (b-t) o
  rw [decomp] at core
  have rest:(step^[b-t]) (o,2^(b-t))=(o,2^(b-t)):=Function.iterate_fixed (step_odd o _ odd_) _
  calc
    (step^[b]) (2^t*o,2^b)=(step^[(b-t)+t]) (2^t*o,2^b):=by congr 1;omega
    _=(step^[b-t]) ((step^[t]) (2^t*o,2^b)):=Function.iterate_add_apply _ _ _ _
    _=(o,2^(b-t)):=by rw [core,rest]

theorem original (b D:ℕ) (pos:0<D) (height:D≤2^b):
    ∃t o,t≤b ∧ Odd o ∧ D=2^t*o ∧ (step^[b]) (D,2^b)=(o,2^(b-t)):=by
  obtain ⟨t,o,odd_,eq_⟩:=Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt pos)
  have op:0<o:=by obtain ⟨s,hs⟩:=odd_;omega
  have low:2^t≤D:=by rw [eq_];exact Nat.le_mul_of_pos_right _ op
  have within:t≤b:=by
    by_contra h
    have power:=Nat.pow_lt_pow_right (by decide:1<2) (Nat.lt_of_not_ge h)
    omega
  refine ⟨t,o,within,odd_,eq_,?_⟩
  rw [eq_]
  exact after_bound b t o odd_ within

end Paper7.NativeRationalHalving
#print axioms Paper7.NativeRationalHalving.original
