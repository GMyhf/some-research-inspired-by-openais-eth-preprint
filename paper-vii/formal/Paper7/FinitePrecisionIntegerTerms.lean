import Paper7.FinitePrecisionIntegerCircuit
import Paper7.PortTableCircuit

/-! Heights of all subexpressions in the actual emitted local-factor
formulas. A bound on the integer leaves gives a linear exponent in the
number of operations even for arbitrary parenthesization. -/

namespace Paper7.IntegerTerms

open TreeDescent FiniteArithmetic
open scoped BigOperators Classical
variable {I J:Type} (x:I→ℤ) (A:ℤ)

def Leaves : Expr ℤ I→Prop
  | .atom w=>|w.eval x|≤A
  | .binary _ p q=>Leaves p ∧ Leaves q

def Values : Expr ℤ I→Prop
  | .atom w=>|w.eval x|≤A
  | .binary o p q=>|(.binary o p q : Expr ℤ I).value x|≤A ∧ Values p ∧ Values q

theorem magnitude (hA:2≤A) (p:Expr ℤ I) (h:Leaves x A p) : |p.value x|≤A^(p.ops+1) := by
  have hp:0≤A:=by omega
  have h1:1≤A:=by omega
  induction p with
  | atom w=>simpa [Expr.value,Expr.ops] using h
  | binary o p q ih jh=>
    have lp:=ih h.1
    have lq:=jh h.2
    cases o with
    | mul=>
      change |p.value x*q.value x|≤_
      rw [abs_mul]
      apply (mul_le_mul lp lq (abs_nonneg _) (pow_nonneg hp _)).trans
      rw [←pow_add]
      exact le_of_eq (congrArg (A^·) (by change p.ops+1+(q.ops+1)=p.ops+q.ops+1+1;omega))
    | add=>
      change |p.value x+q.value x|≤A^(p.ops+q.ops+1+1)
      have l:|p.value x|≤A^(p.ops+q.ops+1):=lp.trans (pow_le_pow_right₀ h1 (by omega))
      have r:|q.value x|≤A^(p.ops+q.ops+1):=lq.trans (pow_le_pow_right₀ h1 (by omega))
      rw [pow_succ]
      apply (abs_add_le ..).trans ((add_le_add l r).trans ?_)
      nlinarith [pow_nonneg hp (p.ops+q.ops+1)]

theorem weaken {A B:ℤ} (h:A≤B) (p:Expr ℤ I) (hs:Values x A p) : Values x B p := by
  induction p with
  | atom w=>exact hs.trans h
  | binary o p q ih jh=>exact ⟨hs.1.trans h,ih hs.2.1,jh hs.2.2⟩

theorem all_values (hA:2≤A) (p:Expr ℤ I) (h:Leaves x A p) :
    Values x (A^(p.ops+1)) p := by
  have h1:1≤A:=by omega
  induction p with
  | atom w=>simpa [Expr.ops,Values,Leaves] using h
  | binary o p q hp hq=>
    refine ⟨magnitude x A hA _ h,weaken x ?_ p (hp h.1),weaken x ?_ q (hq h.2)⟩ <;>
      apply pow_le_pow_right₀ h1 <;> simp only [Expr.ops] <;> omega

theorem sum_leaves (hA:0≤A) (m:ℕ) (f:Fin m→Expr ℤ I) (h:∀i,Leaves x A (f i)) :
    Leaves x A (sumExpr m f) := by
  induction m with
  | zero=>simpa [sumExpr,Leaves,Wire.eval] using hA
  | succ m ih=>exact ⟨h 0,ih _ (fun i=>h i.succ)⟩

theorem prod_leaves (hA:1≤A) (m:ℕ) (f:Fin m→Expr ℤ I) (h:∀i,Leaves x A (f i)) :
    Leaves x A (prodExpr m f) := by
  induction m with
  | zero=>simpa [prodExpr,Leaves,Wire.eval] using hA
  | succ m ih=>exact ⟨h 0,ih _ (fun i=>h i.succ)⟩

theorem sum_list [Fintype J] (hA:0≤A) (f:J→Expr ℤ I) (h:∀j,Leaves x A (f j)) :
    Leaves x A (finiteSum f) :=sum_leaves x A hA _ _ (fun _=>h _)

theorem product [Fintype J] (hA:1≤A) (f:J→Expr ℤ I) (h:∀j,Leaves x A (f j)) :
    Leaves x A (finiteProd f) :=prod_leaves x A hA _ _ (fun _=>h _)

open PortPolynomial PortTableCircuit
variable {E V:Type} [Fintype E] [Fintype V] (owner:E→V)
 (entry:∀v,(Port owner v→Bool)→Expr ℤ I) (basis:E→Bool→Expr ℤ I)
 (hA:1≤A) (he:∀v t,Leaves x A (entry v t)) (hb:∀e t,Leaves x A (basis e t))

include hA he hb in
omit [Fintype V] in
theorem local_leaves (v:V) : Leaves x A (localExpr owner v (entry v) basis) :=
  sum_list x A (by omega) _ (fun t=>⟨he v t,product x A hA _ (fun _=>hb _ _)⟩)

include hA he hb in
theorem side_leaves : Leaves x A (sideExpr owner entry basis) :=
  product x A hA _ (local_leaves x A owner entry basis hA he hb)

#print axioms magnitude
#print axioms all_values
#print axioms side_leaves

end Paper7.IntegerTerms
