import Paper7.LowerNewtonOriginal
import Paper7.NewtonDenseNumerator

/-! A common bank of falling powers serves every multi-index. The next bank
multiplies the selected coordinate powers exactly once per multi-index; all
output linear combinations reuse these same wires. -/

namespace Paper7.LowerNewton

open Paper7.TreeDescent Paper7.HomogeneousCompilation Paper7.DenseNewton
open scoped BigOperators

def monomial (x : Node r D) : Expr ℤ (Pins r (fun _ => D)) :=
  FiniteArithmetic.prodExpr r (fun i => .atom (.inl (pin r (fun _ => D) i (x i))))

def dot (b : Fin K → ℤ) : Expr ℤ (Fin K) :=
  sumExpr K (fun i => .binary .mul (.atom (.inr (b i))) (.atom (.inl i)))

def circuit (nodes : Vector (Node r D) K) (b : Fin K → Fin m → ℤ) : Circuit ℤ (Fin r) (Fin m) :=
  .seq (panels r (fun _ => D))
    (.seq (.bundle fun i => (monomial nodes[i]).compile)
      (.bundle fun j => (dot fun i => b i j).compile))

theorem circuit_gates (nodes : Vector (Node r D) K) (b : Fin K → Fin m → ℤ) :
    (circuit nodes b).gates=2*r*D+r*K+2*m*K := by
  simp [circuit,Circuit.gates,panels_gates,monomial,dot,
    FiniteArithmetic.prodExpr_ops,sumExpr_ops,Expr.ops]
  ring

theorem circuit_value [CommRing R] (φ : ℤ →+* R) (nodes : Vector (Node r D) K)
    (b : Fin K → Fin m → ℤ) (x : Fin r → R) (j : Fin m) :
    (circuit nodes b).evalMap φ x j =
      ∑ k : Fin K, φ (b k j)*∏ i, ∏ h ∈ Finset.range (nodes[k] i).val, (x i-(h:R)) := by
  simp only [circuit, Circuit.evalMap, expr_compile, dot, sumExpr_evalMap, Expr.evalMap,
    Op.eval, Wire.evalMap, Sum.elim_inr, Sum.elim_inl, monomial, product_eval, panels_value]

theorem circuit_bound (nodes : Vector (Node r D) K) (b : Fin K → Fin m → ℤ) (reached : D≤K) :
    (circuit nodes b).gates ≤ 3*(r+m+1)*K := by
  rw [circuit_gates]
  nlinarith [Nat.mul_le_mul_left (2*r) reached]

end Paper7.LowerNewton

#print axioms Paper7.LowerNewton.circuit_gates
#print axioms Paper7.LowerNewton.circuit_value
