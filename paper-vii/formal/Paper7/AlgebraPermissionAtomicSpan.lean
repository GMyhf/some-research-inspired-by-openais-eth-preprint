import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Init.Data.BitVec.Bitblast

/-! Weighted Boolean monomials on the *analytical* bit cube of the
atomic words. A span uses finite XOR combinations of genuine monomials. -/
namespace Paper7.AtomicSpan
open Finset
variable {B:Type*} [DecidableEq B]
def mass (v:B→ℕ) (s:Finset B):ℕ:=∑i∈s,v i
def flag (s x:Finset B):Bool:=decide (s⊆x)
inductive Span (v:B→ℕ) (d:ℕ):(Finset B→Bool)→Prop
  | zero:Span v d (fun _=>false)
  | term (s:Finset B) (bounded:mass v s≤d):Span v d (flag s)
  | xor {f g}:Span v d f→Span v d g→Span v d (fun x=>f x ^^ g x)

variable {v u:B→ℕ}{d e:ℕ}{f g:Finset B→Bool}
theorem transform (h:Span v d f) (bound:∀s:Finset B,mass v s≤d→mass u s≤e):Span u e f:=by
  induction h with
  | zero=>exact .zero
  | term s hs=>exact .term _ (bound s hs)
  | xor _ _ ih ig=>exact .xor ih ig

theorem raise (h:Span v d f) (de:d≤e):Span v e f:=transform h (fun _ hs=>hs.trans de)

theorem constant (b:Bool):Span v d (fun _=>b):=by
  cases b
  · exact .zero
  · simpa [flag] using (Span.term (v:=v) (d:=d) ∅ (by simp [mass]))

theorem flag_and (s t x:Finset B):(flag s x && flag t x)=flag (s∪t) x:=by
  by_cases hs:s⊆x <;> by_cases ht:t⊆x <;> simp [flag,Finset.union_subset_iff,hs,ht]

theorem mass_union (s t:Finset B):mass v (s∪t)≤mass v s+mass v t:=by
  have h:=Finset.sum_union_inter (s₁:=s) (s₂:=t) (f:=v)
  unfold mass
  omega

private theorem term_and (s:Finset B) (hs:mass v s≤d) (h:Span v e g):
    Span v (d+e) (fun x=>flag s x && g x):=by
  induction h with
  | zero=>simpa only [Bool.and_false] using (Span.zero (v:=v) (d:=d+e))
  | term t ht=>simpa only [flag_and] using (Span.term (s∪t) ((mass_union ..).trans (Nat.add_le_add hs ht)))
  | @xor a b ha hb ia ib=>
    convert ia.xor ib using 1
    funext x
    dsimp only
    cases flag s x <;> cases a x <;> cases b x <;> rfl

theorem product (hf:Span v d f) (hg:Span v e g):Span v (d+e) (fun x=>f x && g x):=by
  induction hf with
  | zero=>simpa only [Bool.false_and] using (Span.zero (v:=v) (d:=d+e))
  | term s hs=>exact term_and s hs hg
  | @xor a b ha hb ia ib=>
    convert ia.xor ib using 1
    funext x
    dsimp only
    cases a x <;> cases b x <;> cases g x <;> rfl

theorem complement (h:Span v d f):Span v d (fun x=> !(f x)):=by
  simpa only [Bool.xor_true] using h.xor (constant true)

theorem majority (hf:Span v d f) (hg:Span v d g){h:Finset B→Bool}(hh:Span v d h):
    Span v (2*d) (fun x=>Bool.atLeastTwo (f x) (g x) (h x)):=by
  convert ((product hf hg).xor (product hf hh)).xor (product hg hh) using 1
  · omega
  · funext x
    cases f x <;> cases g x <;> cases h x <;> rfl

def weight (j A c:ℕ):ℕ:=if A+max 1 c≤j then 2^(j-A) else 0

theorem weight_gap (j A c:ℕ):weight j A c=0 ∨ 2^(max 1 c)≤weight j A c:=by
  unfold weight
  split
  · right;apply Nat.pow_le_pow_right (by decide);omega
  · exact Or.inl rfl

theorem weight_shift (j A c a:ℕ):2^a*weight j (A+a) c≤weight j A c:=by
  by_cases h:A+a+max 1 c≤j
  · rw [weight,if_pos h,weight,if_pos (by omega),←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · simp [weight,if_neg h]

omit [DecidableEq B] in
theorem scaled {j:B→ℕ}(A c a:ℕ) (s:Finset B):
    2^a*mass (fun b=>weight (j b) (A+a) c) s≤mass (fun b=>weight (j b) A c) s:=by
  simpa [mass,Finset.mul_sum] using Finset.sum_le_sum (s:=s) (fun i _=>weight_shift (j i) A c a)

theorem small {j:B→ℕ}(A c:ℕ){t:ℕ}(low:t<max 1 c)
    (h:Span (fun b=>weight (j b) A c) (2^t) f):Span (fun b=>weight (j b) A c) 0 f:=by
  apply transform h
  intro s hs
  unfold mass at hs ⊢
  apply Nat.le_zero.mpr
  apply Finset.sum_eq_zero
  intro i hi
  rcases weight_gap (j i) A c with z|large
  · exact z
  · have impossible:=large.trans ((Finset.single_le_sum (f:=fun b=>weight (j b) A c) (fun _ _=>Nat.zero_le _) hi).trans hs)
    exact False.elim ((Nat.pow_lt_pow_right (by decide:1<2) low).not_ge impossible)

#print axioms product
#print axioms majority
#print axioms scaled
#print axioms small
end Paper7.AtomicSpan
