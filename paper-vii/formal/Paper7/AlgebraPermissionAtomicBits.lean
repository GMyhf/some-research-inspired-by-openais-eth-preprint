import Paper7.AlgebraPermissionAtomicSpan

/-! Bit-by-bit semantics of arbitrary actual word additions, carries,
resizing, and shifts. The word at a gate is always its physical representative. -/
namespace Paper7.AtomicBits
open Finset AtomicSpan
variable {B:Type*} [DecidableEq B]
def Regular (v:B→ℕ) (f:Finset B→ℕ):Prop:=∀t,Span v (2^t) (fun x=>(f x).testBit t)

variable {v:B→ℕ}{f g:Finset B→ℕ}
theorem literal (n:ℕ):Regular v (fun _=>n):=fun t=>constant (n.testBit t)

theorem clip (hf:Regular v f) (p:ℕ):Regular v (fun x=>f x%2^p):=by
  intro t
  by_cases h:t<p
  · simpa [Nat.testBit_mod_two_pow,h] using hf t
  · simpa [Nat.testBit_mod_two_pow,h] using (Span.zero (v:=v) (d:=2^t))

theorem carry {p:ℕ} (f g:Finset B→BitVec p)
    (hf:∀t,Span v (2^t) (fun x=>(f x).getLsbD t))
    (hg:∀t,Span v (2^t) (fun x=>(g x).getLsbD t)) (t:ℕ):
    Span v (2^t) (fun x=>BitVec.carry t (f x) (g x) false):=by
  induction t with
  | zero=>simpa only [BitVec.carry_zero] using (Span.zero (v:=v) (d:=2^0))
  | succ t ih=>simpa only [BitVec.carry_succ,pow_succ'] using majority (hf t) (hg t) ih

theorem add (hf:Regular v f) (hg:Regular v g):Regular v (fun x=>f x+g x):=by
  intro t
  let p:=t+1
  let F (x:Finset B):=BitVec.ofNat p (f x)
  let G (x:Finset B):=BitVec.ofNat p (g x)
  have hF (j:ℕ):Span v (2^j) (fun x=>(F x).getLsbD j):=by
    change Span _ _ (fun x=>(f x%2^p).testBit j);exact clip hf p j
  have hG (j:ℕ):Span v (2^j) (fun x=>(G x).getLsbD j):=by
    change Span _ _ (fun x=>(g x%2^p).testBit j);exact clip hg p j
  convert (hF t).xor ((hG t).xor (carry F G hF hG t)) using 1
  funext x
  have h:t<p:=Nat.lt_succ_self _
  have ans:=BitVec.getLsbD_add h (F x) (G x)
  simpa only [F,G,←BitVec.ofNat_add,BitVec.getLsbD_ofNat,h,decide_true,Bool.true_and] using ans

theorem sum {J:Type*} (s:Finset J) (u:J→Finset B→ℕ) (hu:∀i∈s,Regular v (u i)):
    Regular v (fun x=>∑i∈s,u i x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (literal (v:=v) 0)
  | @insert i s hi ih=>
    simp only [Finset.sum_insert hi]
    exact add (hu i (by simp)) (ih (fun k hk=>hu k (by simp [hk])))

theorem place {h:Finset B→Bool} {t:ℕ} (hh:Span v (2^t) h):
    Regular v (fun x=>if h x then 2^t else 0):=by
  intro j
  by_cases he:t=j
  · subst j;convert hh using 1;funext x;cases hX:h x <;> simp [hX]
  · convert (Span.zero (v:=v ) (d:=2^j)) using 1
    funext x;cases hX:h x <;> simp [hX,he]

theorem window (n p:ℕ):(∑j∈range p,2^j*(n.testBit j).toNat)=n%2^p:=by
  induction p with
  | zero=>simp [Nat.mod_one]
  | succ p ih=>rw [Finset.sum_range_succ,ih,Nat.mod_pow_succ,Nat.toNat_testBit]

theorem switch {b:Finset B→Bool} (hb:Span v 0 b) (hf:Regular v f) (hg:Regular v g):
    Regular v (fun x=>if b x then f x else g x):=by
  intro j
  have A:=product hb (hf j)
  have D:=product (complement hb) (hg j)
  convert A.xor D using 1
  · omega
  · funext x
    dsimp only
    cases b x <;> simp

#print axioms carry
#print axioms add
#print axioms switch
end Paper7.AtomicBits
