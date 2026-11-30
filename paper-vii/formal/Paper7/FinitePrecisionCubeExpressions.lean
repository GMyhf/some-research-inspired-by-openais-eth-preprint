import Paper7.FinitePrecisionNumericalPorts

/-! Every partial sum and product in the actual Boolean indicator
expression. The sum invariant charges the sum of absolute values of
the surviving terms, so signs and arbitrary summation order are allowed. -/

namespace Paper7.CubeExpressions
open TreeDescent FiniteArithmetic IntegerTerms PortTableCircuit PortPolynomial
open scoped BigOperators Classical
variable {I:Type} (x:I→ℤ)

theorem top (p:Expr ℤ I) (h:Values x 1 p) : |p.value x|≤1:=by cases p <;> first | exact h | exact h.1

theorem mul (p q:Expr ℤ I) (hp:Values x 1 p) (hq:Values x 1 q) : Values x 1 (.binary .mul p q):=by
  refine ⟨?_,hp,hq⟩
  change |p.value x*q.value x|≤1
  rw [abs_mul];exact (mul_le_mul (top x p hp) (top x q hq) (abs_nonneg _) (by decide)).trans_eq (one_mul _)

theorem expr_eq (p:Expr ℤ I) : p.value x=exprValue x p := by
  induction p with
  | atom w=>rfl
  | binary o p q hp hq=>cases o <;> simp [Expr.value,exprValue,Op.eval,operation,hp,hq]

theorem sum_val (n:ℕ) (f:Fin n→Expr ℤ I) : (sumExpr n f).value x=∑j,(f j).value x :=
  TreeDescent.sumExpr_value n f x

theorem prod_val {A:Type} [Fintype A] (f:A→Expr ℤ I) : (finiteProd f).value x=∏i,(f i).value x := by
  simp only [expr_eq,finiteProd_value]

theorem sum_safe (n:ℕ) (f:Fin n→Expr ℤ I) (h:∀i,Values x 1 (f i))
    (mass:(∑i,|(f i).value x|)≤1) : Values x 1 (sumExpr n f) := by
  induction n with
  | zero=>change |(0:ℤ)|≤1;norm_num
  | succ n ih=>
    have rest:(∑i:Fin n,|(f i.succ).value x|)≤1:=by
      rw [Fin.sum_univ_succ] at mass;have:=abs_nonneg ((f 0).value x);omega
    refine ⟨?_,h 0,ih _ (fun i=>h i.succ) rest⟩
    change |(sumExpr (n+1) f).value x|≤1
    rw [sum_val];exact (Finset.abs_sum_le_sum_abs ..).trans mass

theorem product_safe (n:ℕ) (f:Fin n→Expr ℤ I) (h:∀i,Values x 1 (f i)) :
    Values x 1 (prodExpr n f) := by
  induction n with
  | zero=>change |(1:ℤ)|≤1;norm_num
  | succ n ih=>exact mul x _ _ (h 0) (ih _ (fun i=>h i.succ))

theorem product {A:Type} [Fintype A] (f:A→Expr ℤ I) (h:∀i,Values x 1 (f i)) :
    Values x 1 (finiteProd f):=product_safe x _ _ (fun _=>h _)

theorem single {A:Type} [Fintype A] (f:A→Expr ℤ I) (h:∀i,Values x 1 (f i)) (w:A)
    (unique:∀i,i≠w→(f i).value x=0) : Values x 1 (finiteSum f) := by
  apply sum_safe x _ _ (fun _=>h _)
  rw [Equiv.sum_comp (Fintype.equivFin A).symm (fun i=>|(f i).value x|)]
  rw [Fintype.sum_eq_single w (fun i hi=>by rw [unique i hi,abs_zero])]
  exact top x _ (h _)

variable {E V:Type} [Fintype E] [Fintype V] (owner:E→V)
variable (basis:E→Bool→Expr ℤ I) (word:E→Bool)
variable (hb:∀e b,Values x 1 (basis e b)) (hval:∀e b,(basis e b).value x=if b=word e then 1 else 0)

include hb hval in
omit [Fintype V] in
theorem local_safe (v:V) (entry:(Port owner v→Bool)→Expr ℤ I) (he:∀a,Values x 1 (entry a)) :
    Values x 1 (localExpr owner v entry basis) := by
  let w:Port owner v→Bool:=fun p=>word p.val
  apply single x _ (fun a=>mul x _ _ (he a) (product x _ (fun p=>hb p.val (a p)))) w
  intro a ha
  obtain ⟨p,hp⟩:=Function.ne_iff.mp ha
  have miss:a p≠word p.val:=hp
  change (entry a).value x*(finiteProd (fun p:Port owner v=>basis p.val (a p))).value x=0
  rw [prod_val]
  have z:(basis p.val (a p)).value x=0:=by rw [hval,if_neg miss]
  rw [Finset.prod_eq_zero (Finset.mem_univ p) z,mul_zero]

include hb hval in
theorem side_safe (entry:∀v,(Port owner v→Bool)→Expr ℤ I) (he:∀v a,Values x 1 (entry v a)) :
    Values x 1 (sideExpr owner entry basis) :=
  product x _ (fun v=>local_safe x owner basis word hb hval v (entry v) (he v))

#print axioms local_safe
#print axioms side_safe
end Paper7.CubeExpressions
