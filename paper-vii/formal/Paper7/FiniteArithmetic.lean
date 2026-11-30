import Paper7.AlgebraTreeCircuit
import Mathlib.Data.Fintype.EquivFin

/-! Finite sums, products and output bundles emitted as actual arithmetic
circuits. The semantics requires only a commutative semiring. -/

namespace Paper7.FiniteArithmetic

open TreeDescent
open scoped BigOperators

variable {R : Type*} [CommSemiring R] {I J O : Type}

def operation (o : Op) (a b : R) : R := match o with
  | .add => a+b
  | .mul => a*b

def evaluate : {I O : Type} → Circuit R I O → (I → R) → O → R
  | _, _, .wiring f, x => fun i => (f i).elim x id
  | _, _, .gate op a b, x => fun _ => operation op (a.elim x id) (b.elim x id)
  | _, _, .seq p q, x => evaluate q (evaluate p x)
  | _, _, .par p q, x => Sum.elim (evaluate p x) (evaluate q x)
  | _, _, .bundle ps, x => fun i => evaluate (ps i) x ()

def exprValue (x : I → R) : Expr R I → R
  | .atom a => a.elim x id
  | .binary op a b => operation op (exprValue x a) (exprValue x b)

theorem compiled_expr (e : Expr R I) (x : I → R) : evaluate e.compile x ()=exprValue x e := by
  induction e <;> simp_all [Expr.compile,evaluate,exprValue]

theorem sumExpr_value (n : ℕ) (f : Fin n → Expr R I) (x : I → R) :
    exprValue x (sumExpr n f)=∑ i, exprValue x (f i) := by
  induction n with
  | zero => simp [sumExpr,exprValue]
  | succ n ih => simp [sumExpr,exprValue,operation,Fin.sum_univ_succ,ih]

def prodExpr : (n : ℕ) → (Fin n → Expr R I) → Expr R I
  | 0, _ => .atom (.inr 1)
  | n+1, f => .binary .mul (f 0) (prodExpr n (fun i => f i.succ))

theorem prodExpr_value (n : ℕ) (f : Fin n → Expr R I) (x : I → R) :
    exprValue x (prodExpr n f)=∏ i, exprValue x (f i) := by
  induction n with
  | zero => simp [prodExpr,exprValue]
  | succ n ih => simp [prodExpr,exprValue,operation,Fin.prod_univ_succ,ih]

theorem prodExpr_ops (n : ℕ) (f : Fin n → Expr R I) :
    (prodExpr n f).ops=(∑ i, (f i).ops)+n := by
  induction n with
  | zero => simp [prodExpr,Expr.ops]
  | succ n ih => simp [prodExpr,Expr.ops,Fin.sum_univ_succ,ih]; omega

noncomputable def finiteSum [Fintype J] (f : J → Expr R I) : Expr R I :=
  sumExpr (Fintype.card J) (fun i => f ((Fintype.equivFin J).symm i))

noncomputable def finiteProd [Fintype J] (f : J → Expr R I) : Expr R I :=
  prodExpr (Fintype.card J) (fun i => f ((Fintype.equivFin J).symm i))

theorem finiteSum_value [Fintype J] (f : J → Expr R I) (x : I → R) :
    exprValue x (finiteSum f)=∑ j, exprValue x (f j) := by
  rw [finiteSum,sumExpr_value]
  exact Equiv.sum_comp (Fintype.equivFin J).symm (fun j => exprValue x (f j))

theorem finiteProd_value [Fintype J] (f : J → Expr R I) (x : I → R) :
    exprValue x (finiteProd f)=∏ j, exprValue x (f j) := by
  rw [finiteProd,prodExpr_value]
  exact Equiv.prod_comp (Fintype.equivFin J).symm (fun j => exprValue x (f j))

theorem finiteSum_ops [Fintype J] (f : J → Expr R I) :
    (finiteSum f).ops=(∑ j, (f j).ops)+Fintype.card J := by
  rw [finiteSum,sumExpr_ops]
  exact congrArg (·+Fintype.card J)
    (Equiv.sum_comp (Fintype.equivFin J).symm (fun j => (f j).ops))

theorem finiteProd_ops [Fintype J] (f : J → Expr R I) :
    (finiteProd f).ops=(∑ j, (f j).ops)+Fintype.card J := by
  rw [finiteProd,prodExpr_ops]
  exact congrArg (·+Fintype.card J)
    (Equiv.sum_comp (Fintype.equivFin J).symm (fun j => (f j).ops))

noncomputable def collect [Fintype J] (f : J → Expr R I) : Circuit R I J :=
  .seq (.bundle fun i : Fin (Fintype.card J) => (f ((Fintype.equivFin J).symm i)).compile)
    (.wiring fun j => .inl (Fintype.equivFin J j))

theorem collect_value [Fintype J] (f : J → Expr R I) (x : I → R) (j : J) :
    evaluate (collect f) x j=exprValue x (f j) := by
  simp [collect,evaluate,compiled_expr]

omit [CommSemiring R] in
theorem collect_ops [Fintype J] (f : J → Expr R I) :
    (collect f).gates=∑ j, (f j).ops := by
  simp only [collect,Circuit.gates,Expr.compile_ops,add_zero]
  exact Equiv.sum_comp (Fintype.equivFin J).symm (fun j => (f j).ops)

#print axioms compiled_expr
#print axioms finiteSum_value
#print axioms finiteProd_value
#print axioms collect_value
#print axioms collect_ops

end Paper7.FiniteArithmetic
