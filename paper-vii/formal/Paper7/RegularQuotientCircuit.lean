import Paper7.RegularInverseCircuit

/-! From a shared numerator/denominator DAG to all Taylor coefficients
through d. This constructs a division-free circuit of quadratic truncation
overhead, with all internal coefficient wires actually materialized. -/

namespace Paper7.RegularQuotientCircuit

open scoped BigOperators
open SharedCircuit TreeDescent HomogeneousCompilation PowerSeries

variable {R S : Type*} {I : Type} [CommRing R] [CommRing S]

def productExpr {d : ℕ} (k : Fin (d+1)) :
    Expr R (Fin (d+1) ⊕ Fin (d+1)) :=
  sumExpr (k.val+1) fun j => .binary .mul
    (.atom (.inl (.inl (convolutionLeft k j))))
    (.atom (.inl (.inr (convolutionRight k j))))

theorem product_cost {d : ℕ} (k : Fin (d+1)) :
    (productExpr (R:=R) k).ops≤2*(d+1) := by
  simp [productExpr,sumExpr_ops,Expr.ops]
  omega

theorem product_correct (f : R →+* S) {d : ℕ} (k : Fin (d+1))
    (A B : PowerSeries S) :
    (productExpr (R:=R) k).evalMap f
      (Sum.elim (fun i => coeff i.val A) (fun i => coeff i.val B))=coeff k.val (A*B) := by
  simp only [productExpr,sumExpr_evalMap,Expr.evalMap,Wire.evalMap,Sum.elim_inl,
    Sum.elim_inr,Op.eval,convolutionLeft,convolutionRight,coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A*coeff j B) k.val]
  exact Fin.sum_univ_eq_sum_range (fun j => coeff j A*coeff (k.val-j) B) (k.val+1)

def quotient (d : ℕ) {n : ℕ} (p : Program (ArithGate I R) n)
    (u v : Fin n) (a : R) : Circuit R I (Fin (d+1)) :=
  .seq (compileCoefficients d p)
    (.seq (.par
      (.wiring fun k => .inl (.inr (u,k)))
      (.seq (.wiring fun k => .inl (.inr (v,k))) (RegularInverseCircuit.inverse d a)))
      (.bundle fun k => (productExpr k).compile))

theorem quotient_cost (d : ℕ) {n : ℕ} (p : Program (ArithGate I R) n)
    (u v : Fin n) (a : R) :
    (quotient d p u v a).gates≤(2*n+3)*(d+1)^2 := by
  simp only [quotient,Circuit.gates,Expr.compile_ops,zero_add]
  have hp := compileCoefficients_cost d p
  have hi := RegularInverseCircuit.inverse_cost d a
  have hq : (∑ k : Fin (d+1), (productExpr (R:=R) k).ops)≤2*(d+1)^2 := by
    calc
      _≤∑ _ : Fin (d+1), 2*(d+1) := Finset.sum_le_sum fun k _ => product_cost k
      _=_ := by simp; ring
  nlinarith

theorem quotient_correct (f : R →+* S) (d : ℕ) {n : ℕ}
    (p : Program (ArithGate I R) n) (u v : Fin n) (a : R)
    (x : I → S) (unit : Sˣ) (ha : f a=(↑unit⁻¹:S)) (k : Fin (d+1)) :
    let polynomials := (p.mapConstants (Polynomial.C.comp f)).values
      (fun i => Polynomial.C (x i)*Polynomial.X)
    (quotient d p u v a).evalMap f x k=
      coeff k.val ((polynomials u:PowerSeries S)*
        invOfUnit (polynomials v:PowerSeries S) unit) := by
  dsimp only
  let polynomials := (p.mapConstants (Polynomial.C.comp f)).values
    (fun i => Polynomial.C (x i)*Polynomial.X)
  have hp := compileCoefficients_correct f d p x
  change (productExpr k).compile.evalMap f
    (Sum.elim
      (fun j => (compileCoefficients d p).evalMap f x (.inr (u,j)))
      ((RegularInverseCircuit.inverse d a).evalMap f
        (fun j => (compileCoefficients d p).evalMap f x (.inr (v,j))))) ()=_
  rw [hp]
  change (productExpr k).compile.evalMap f
    (Sum.elim (fun j => (polynomials u).coeff j.val)
      ((RegularInverseCircuit.inverse d a).evalMap f
        (fun j => (polynomials v).coeff j.val))) ()=_
  have hi : (RegularInverseCircuit.inverse d a).evalMap f
      (fun j => (polynomials v).coeff j.val)=
        fun j => coeff j.val (invOfUnit (polynomials v:PowerSeries S) unit) := by
    funext j
    simpa only [Polynomial.coeff_coe] using
      RegularInverseCircuit.inverse_correct f d a (polynomials v) unit ha j
  rw [hi,expr_compile]
  simpa only [Polynomial.coeff_coe] using
    product_correct f k (polynomials u) (invOfUnit (polynomials v) unit)

#print axioms product_correct
#print axioms quotient_cost
#print axioms quotient_correct

end Paper7.RegularQuotientCircuit
