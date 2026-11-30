import Paper7.AlgebraPermissionAtomicProgram

/-! Obtain a single weighted bit without receiving its analysis label
as numerical input. Public caps are clamped independently to its remaining
weight. Parallel dependencies use a common preceding phase. -/
namespace Paper7.AtomicLiterals
open Finset AtomicSpan FinitePrecision AtomicProgram
variable {I:Type} [DecidableEq I] {w:I→ℕ} {c:ℕ} {D:Set (Cube w)} {L:List ℕ}
def Ready (c:ℕ) (D:Set (Cube w)) (L:List ℕ) (v:Cube w→ℕ):Prop:=
  ∀p,0<p→Build w c D L p (fun x=>(v x:Word p))

theorem constant (n:ℕ):Ready c D L (fun _=>n):=fun p hp=>.const _ _ p hp (n:Word p)

theorem plus {f g:Cube w→ℕ} (hf:Ready c D L f) (hg:Ready c D L g):Ready c D L (fun x=>f x+g x):=by
  intro p hp;simpa only [Nat.cast_add] using (hf p hp).add (hg p hp)

theorem times {f g:Cube w→ℕ} (hf:Ready c D L f) (hg:Ready c D L g):Ready c D L (fun x=>f x*g x):=by
  intro p hp;simpa only [Nat.cast_mul] using (hf p hp).mul (hg p hp)

theorem residue {f:Cube w→ℕ} (hf:Ready c D L f) (k:ℕ):Ready c D L (fun x=>f x%2^k):=by
  intro p hp
  by_cases z:k=0
  · subst k;simpa only [pow_zero,Nat.mod_one] using constant (c:=c) (D:=D) (L:=L) 0 p hp
  · simpa only [ZMod.val_natCast] using (hf k (Nat.pos_of_ne_zero z)).resize p hp

theorem original (b:Bit w):Ready c D [] (fun x=>2^b.2.val*(flag {b} x).toNat):=by
  have Y:Ready c D [] (fun x=>(native w b.1 x).val):=fun p hp=>(Build.atom (c:=c) D [] b.1 (by have:=b.2.isLt;omega)).resize p hp
  intro p hp
  have top:=residue Y (b.2.val+1) p hp
  have bot:=residue Y b.2.val p hp
  apply (top.sub bot).agree
  intro x _
  apply sub_eq_iff_eq_add.mpr
  dsimp only
  rw [←Nat.cast_add,Nat.mod_pow_succ,←Nat.toNat_testBit,native_digit]
  simp [flag,Nat.add_comm]

theorem quotient_value (k p n:ℕ):
    2^k∣(((2^k*n:ℕ):Word (k+p))).val ∧ publicShift p k ((2^k*n:ℕ):Word (k+p))=(n:Word p):=by
  have e:(((2^k*n:ℕ):Word (k+p))).val=2^k*(n%2^p):=by
    rw [ZMod.val_natCast,pow_add,Nat.mul_mod_mul_left]
  rw [publicShift,e,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  exact ⟨dvd_mul_right ..,by simp⟩

theorem phase {f:Cube w→ℕ} {e:ℕ} (hf:Ready c D L (fun x=>2^e*f x)) (a:ℕ):
    Ready c D (a::L) (fun x=>2^(e-a)*f x):=by
  let k:=min e a
  have split_:e=k+(e-a):=by dsimp [k];omega
  have repr (x:Cube w):2^e*f x=2^k*(2^(e-a)*f x):=by
    conv_lhs=>rw [split_,pow_add]
    ring
  intro p hp
  let numerator (x:Cube w):Word (k+p):=((2^k*(2^(e-a)*f x):ℕ):Word (k+p))
  have wired:Build w c D L (k+p) numerator:=(hf (k+p) (by omega)).agree (fun x _=>congrArg Nat.cast (repr x))
  exact (wired.shift (min_le_right ..) hp (fun x _=>(quotient_value k p (2^(e-a)*f x)).1)).agree
    (fun x _=>(quotient_value k p (2^(e-a)*f x)).2)

theorem weighted (L:List ℕ) (b:Bit w):
    Ready c D L (fun x=>2^(b.2.val-L.sum)*(flag {b} x).toNat):=by
  induction L with
  | nil=>simpa using original (c:=c) (D:=D) b
  | cons a L ih=>
    simpa only [List.sum_cons,Nat.sub_sub,Nat.add_comm a _] using phase ih a

theorem low (b:Bit w) (bound:b.2.val<L.sum+max 1 c):
    Ready c D L (fun x=>(flag {b} x).toNat):=by
  let e:=b.2.val-L.sum
  have num:=weighted (c:=c) (D:=D) L b
  by_cases zero:e=0
  · simpa only [show b.2.val-L.sum=0 from zero,pow_zero,one_mul] using num
  have cheap:e<c:=by dsimp [e] at *;omega
  let test (x:Cube w):Word (e+1):=((2^e*(flag {b} x).toNat:ℕ):Word (e+1))
  have sense:Build w c D L (e+1) test:=num (e+1) (by omega)
  have live (x:Cube w):(test x).val.testBit e=flag {b} x:=by
    simp only [test,ZMod.val_natCast,Nat.testBit_mod_two_pow]
    cases flag {b} x <;> simp
  intro p hp
  apply Build.branch e (Nat.lt_succ_self e) cheap sense
  · apply (Build.const _ _ p hp (0:Word p)).agree
    intro x hx
    have bit_:= (live x).symm.trans hx.2
    simp only [bit_,Bool.toNat_false,Nat.cast_zero]
  · apply (Build.const _ _ p hp (1:Word p)).agree
    intro x hx
    have bit_:= (live x).symm.trans hx.2
    simp only [bit_,Bool.toNat_true,Nat.cast_one]

#print axioms original
#print axioms weighted
#print axioms low
end Paper7.AtomicLiterals
