import Paper7.AlgebraPermissionAtomicBits
import Paper7.FinitePrecisionWord

/-! Word-ring operations and parallel schedule transitions at the exact
dyadic Boolean grades, including arbitrary least-representative lifts. -/
namespace Paper7.AtomicArithmetic
open Finset AtomicSpan AtomicBits FinitePrecision
variable {B:Type*} [DecidableEq B] (j:B→ℕ) (A c:ℕ)
abbrev weights:B→ℕ:=fun i=>weight (j i) A c
def Good {p:ℕ} (f:Finset B→Word p):Prop:=Regular (weights j A c) (fun x=>(f x).val)

theorem pair {a b:Finset B→Bool} {s t:ℕ} (ha:Span (weights j A c) (2^s) a)
    (hb:Span (weights j A c) (2^t) b):Span (weights j A c) (2^(s+t)) (fun x=>a x && b x):=by
  by_cases hs:s=0
  · subst s;simpa using product (small A c (by omega) ha) hb
  by_cases ht:t=0
  · subst t;simpa using product ha (small A c (by omega) hb)
  apply raise (product ha hb)
  rw [pow_add]
  have hS:2≤2^s:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤s by omega)
  have hT:2≤2^t:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤t by omega)
  rcases le_total (2^s) (2^t) with h|h
  · exact (show 2^s+2^t≤2*2^t by omega).trans (Nat.mul_le_mul_right _ hS)
  · exact (show 2^s+2^t≤2^s*2 by omega).trans (Nat.mul_le_mul_left _ hT)

theorem nat_product {f g:Finset B→ℕ} (hf:Regular (weights j A c) f)
    (hg:Regular (weights j A c) g) (p q:ℕ) (fp:∀x,f x<2^p) (gq:∀x,g x<2^q):
    Regular (weights j A c) (fun x=>f x*g x):=by
  have piece (s t:ℕ):Regular (weights j A c)
      (fun x=>(2^s*((f x).testBit s).toNat) * (2^t*((g x).testBit t).toNat)):=by
    convert place (pair j A c (hf s) (hg t)) using 1
    funext x
    dsimp only
    cases (f x).testBit s <;> cases (g x).testBit t <;> simp [pow_add]
  have ready:=sum (range p) _ (fun s _=>sum (range q) _ (fun t _=>piece s t))
  convert ready using 1
  funext x
  dsimp only
  simp only [←Finset.mul_sum,←Finset.sum_mul,window,Nat.mod_eq_of_lt (fp x),Nat.mod_eq_of_lt (gq x)]

theorem add {p:ℕ}{f g:Finset B→Word p} (hf:Good j A c f) (hg:Good j A c g):
    Good j A c (fun x=>f x+g x):=by
  simpa only [Good,ZMod.val_add] using clip (AtomicBits.add hf hg) p

theorem mul {p:ℕ}{f g:Finset B→Word p} (hf:Good j A c f) (hg:Good j A c g):
    Good j A c (fun x=>f x*g x):=by
  simpa only [Good,ZMod.val_mul] using clip (nat_product j A c hf hg p p (fun x=>ZMod.val_lt (f x)) (fun x=>ZMod.val_lt (g x))) p

theorem sub {p:ℕ}{f g:Finset B→Word p} (hf:Good j A c f) (hg:Good j A c g):
    Good j A c (fun x=>f x-g x):=by
  have neg:Good j A c (fun _=> (-1:Word p)):=literal _
  simpa only [neg_one_mul,sub_eq_add_neg] using add j A c hf (mul j A c neg hg)

theorem power {p:ℕ}{f:Finset B→Word p} (hf:Good j A c f) (n:ℕ):
    Good j A c (fun x=>f x^n):=by
  induction n with
  | zero=>simpa using (literal (v:=weights j A c) (1:Word p).val)
  | succ n ih=>simpa only [pow_succ] using mul j A c ih hf

theorem resize {p:ℕ}{f:Finset B→Word p} (hf:Good j A c f) (q:ℕ):
    Good j A c (fun x=>((f x).val:Word q)):=by
  simpa only [Good,ZMod.val_natCast] using clip hf q

theorem transition {f:Finset B→ℕ} (hf:Regular (weights j A c) f) (a k:ℕ) (hk:k≤a):
    Regular (weights j (a+A) c) (fun x=>f x/2^k):=by
  intro t
  simp_rw [Nat.testBit_div_two_pow]
  apply transform (hf (t+k))
  intro s hs
  have sc:=scaled (j:=j) A c a s
  rw [Nat.add_comm A a] at sc
  change _≤2^t
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  calc
    _≤2^a*mass (weights j (a+A) c) s:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)
    _≤mass (weights j A c) s:=sc
    _≤2^k*2^t:=by rw [←pow_add,Nat.add_comm k t];exact hs

#print axioms nat_product
#print axioms resize
#print axioms transition
end Paper7.AtomicArithmetic
