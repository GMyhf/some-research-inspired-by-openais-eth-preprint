import Paper7.FinitePrecisionNativePackets
import Paper7.FiniteArithmetic

/-! Materialized per-packet sums compile to actual ordinary arithmetic
circuits of the stated single-exponential size. -/

namespace Paper7.NativePackets

open TreeDescent FiniteArithmetic
open scoped BigOperators

variable {a B:ℕ} (G:Layout a B) {R:Type} [CommRing R]

inductive Port (G:Layout a B) where
  | row (k:Fin B) (i:Fin (G.rows k)) (b:Bool)
  | col (k:Fin B) (j:Fin (G.cols k)) (b:Bool)
  | matrix (k:Fin B) (i:Fin (G.rows k)) (j:Fin (G.cols k))

def data (r:RowUnary G R) (c:ColUnary G R) (K:MatrixEntry G R) : Port G→R
  | .row k i b=>r k i b
  | .col k j b=>c k j b
  | .matrix k i j=>K k i j

noncomputable def formExpr (k:Fin B) (x:Fin (G.cols k)→Bool) (i:Fin (G.rows k)) : Expr R (Port G) :=
  finiteSum (fun j=>if x j then .atom (.inl (.matrix k i j)) else .atom (.inr 0))

noncomputable def rowExpr (k:Fin B) (x:Fin (G.cols k)→Bool) (i:Fin (G.rows k)) : Expr R (Port G) :=
  let r0:=Expr.atom (.inl (.row k i false))
  let r1:=Expr.atom (.inl (.row k i true))
  .binary .add r0 (.binary .mul (.binary .add r1 (.binary .mul (.atom (.inr (-1))) r0)) (formExpr G k x i))

noncomputable def assignmentExpr (k:Fin B) (x:Fin (G.cols k)→Bool) : Expr R (Port G) :=
  .binary .mul (finiteProd (fun j=>.atom (.inl (.col k j (x j))))) (finiteProd (rowExpr G k x))

noncomputable def packetExpr : Expr R (Port G) :=
  finiteProd (fun k=>finiteSum (assignmentExpr G k))

theorem form_value (r:RowUnary G R) (c:ColUnary G R) (K:MatrixEntry G R) (k:Fin B)
    (x:Fin (G.cols k)→Bool) (i:Fin (G.rows k)) :
    exprValue (data G r c K) (formExpr G k x i)=form G K k x i := by
  rw [formExpr,finiteSum_value,form]
  apply Finset.sum_congr rfl
  intro j _
  cases x j <;> simp [exprValue,data]

theorem packet_value (r:RowUnary G R) (c:ColUnary G R) (K:MatrixEntry G R) :
    evaluate (packetExpr (R:=R) G).compile (data G r c K) ()=small G r c K := by
  rw [compiled_expr]
  simp only [packetExpr,finiteProd_value,finiteSum_value,assignmentExpr,exprValue,operation,
    rowExpr,Sum.elim_inl,Sum.elim_inr,data,form_value,id_eq,neg_one_mul,sub_eq_add_neg,small]

theorem form_cost (k:Fin B) (x:Fin (G.cols k)→Bool) (i:Fin (G.rows k)) :
    (formExpr (R:=R) G k x i).ops=G.cols k := by
  rw [formExpr,finiteSum_ops]
  have e (j:Fin (G.cols k)) : (if x j then Expr.atom (.inl (Port.matrix k i j)) else
       Expr.atom (.inr (0:R))).ops=0 := by cases x j <;> simp [Expr.ops]
  simp only [e,Finset.sum_const_zero,zero_add,Fintype.card_fin]

theorem assignment_cost (k:Fin B) (x:Fin (G.cols k)→Bool) :
    (assignmentExpr (R:=R) G k x).ops=G.cols k+G.rows k*(G.cols k+5)+1 := by
  simp only [assignmentExpr,rowExpr,Expr.ops,finiteProd_ops,form_cost,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  ring

theorem packet_cost :
    (packetExpr (R:=R) G).compile.gates=
      (∑k,2^(G.cols k)*(G.cols k+G.rows k*(G.cols k+5)+2))+B := by
  rw [Expr.compile_ops,packetExpr,finiteProd_ops]
  simp only [finiteSum_ops,assignment_cost,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  congr 1

theorem packet_cost_bound :
    (packetExpr (R:=R) G).compile.gates≤B*(2^(2^a)*(2^a+2^a*(2^a+5)+2))+B := by
  rw [packet_cost]
  apply Nat.add_le_add_right
  calc
    _≤∑_k:Fin B,2^(2^a)*(2^a+2^a*(2^a+5)+2) := by
      apply Finset.sum_le_sum
      intro k _
      have hr : G.rows k≤2^a := by simpa using Fintype.card_le_of_injective _ (G.row_inj k)
      have hc : G.cols k≤2^a := by simpa using Fintype.card_le_of_injective _ (G.col_inj k)
      gcongr
      decide
    _=_ := by simp

#print axioms packet_value
#print axioms packet_cost
#print axioms packet_cost_bound

end Paper7.NativePackets
