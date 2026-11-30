import Paper7.RegularPortLifting

/-! Sharing among different rational ports is retained: the entire cleared
coefficient DAG is emitted once, followed by one quadratic-cost reciprocal
and product for each named output. -/

namespace Paper7.SharedRegularPorts

open scoped BigOperators
open SharedCircuit TreeDescent HomogeneousCompilation PowerSeries RationalCircuit

variable {I K : Type} {R S : Type*} [CommRing R] [CommRing S]

def tail (d : ℕ) {n : ℕ} (u v : Fin n) (a : R) :
    Circuit R (HomogeneousCompilation.State I n d) (Fin (d+1)) :=
  .seq (.par (.wiring fun k => .inl (.inr (u,k)))
    (.seq (.wiring fun k => .inl (.inr (v,k))) (RegularInverseCircuit.inverse d a)))
    (.bundle fun k => (RegularQuotientCircuit.productExpr k).compile)

theorem tail_cost (d : ℕ) {n : ℕ} (u v : Fin n) (a : R) :
    (tail (I:=I) d u v a).gates≤3*(d+1)^2 := by
  simp only [tail,Circuit.gates,Expr.compile_ops,zero_add]
  have hi := RegularInverseCircuit.inverse_cost d a
  have hq : (∑ k : Fin (d+1), (RegularQuotientCircuit.productExpr (R:=R) k).ops)≤2*(d+1)^2 := by
    calc
      _≤∑ _ : Fin (d+1), 2*(d+1) :=
        Finset.sum_le_sum fun k _ => RegularQuotientCircuit.product_cost k
      _=_ := by simp; ring
  omega

theorem tail_correct (f : R →+* S) (d : ℕ) {n : ℕ}
    (u v : Fin n) (a : R) (x : I → S) (polynomials : Fin n → Polynomial S)
    (unit : Sˣ) (ha : f a=(↑unit⁻¹:S)) (k : Fin (d+1)) :
    (tail d u v a).evalMap f (valuedState x polynomials) k=
      coeff k.val ((polynomials u:PowerSeries S)*invOfUnit (polynomials v:PowerSeries S) unit) := by
  change (RegularQuotientCircuit.productExpr k).compile.evalMap f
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
    RegularQuotientCircuit.product_correct f k (polynomials u) (invOfUnit (polynomials v) unit)

variable {F : Type*} [Field F] [Fintype K]

def trace {n : ℕ} (p : Program (RationalCircuit.Gate I F) n) (o : Fin n) : Trace I F :=
  ⟨n,p,o⟩

noncomputable def compile (d : ℕ) {n : ℕ} (p : Program (RationalCircuit.Gate I F) n)
    (o : K → Fin n) : Circuit F I (K × Fin (d+1)) :=
  .seq (compileCoefficients d (RationalCircuit.compile p).body)
    (CircuitFamily.parallel fun k => tail d ((RationalCircuit.compile p).numerator (o k))
      ((RationalCircuit.compile p).denominator (o k))
      (RegularTraceCircuit.originDen (trace p (o k)))⁻¹)

theorem compile_cost (d : ℕ) {n : ℕ} (p : Program (RationalCircuit.Gate I F) n)
    (o : K → Fin n) : (compile d p o).gates≤(8*n+2+3*Fintype.card K)*(d+1)^2 := by
  simp only [compile,Circuit.gates,CircuitFamily.parallel_cost]
  have hp := compileCoefficients_cost d (RationalCircuit.compile p).body
  have hn := RationalCircuit.cleared_cost p
  have ht : (∑ k : K, (tail (I:=I) d ((RationalCircuit.compile p).numerator (o k))
      ((RationalCircuit.compile p).denominator (o k))
      (RegularTraceCircuit.originDen (trace p (o k)))⁻¹).gates)≤
        Fintype.card K*(3*(d+1)^2) := by
    calc
      _≤∑ _ : K, 3*(d+1)^2 := Finset.sum_le_sum fun k _ => tail_cost _ _ _ _
      _=_ := by simp
  have hmul := Nat.mul_le_mul_right ((d+1)^2) (show 2*(RationalCircuit.compile p).length≤8*n+2 by omega)
  nlinarith

theorem compile_correct (d : ℕ) {n : ℕ} (p : Program (RationalCircuit.Gate I F) n)
    (o : K → Fin n) (h : ∀ k, RegularTraceCircuit.originDen (trace p (o k))≠0)
    (k : K) (j : Fin (d+1)) :
    (compile d p o).evalMap MvPolynomial.C MvPolynomial.X (k,j)=
      coeff j.val (RegularTraceCircuit.germ (trace p (o k)) (h k)) := by
  change (CircuitFamily.parallel _).evalMap MvPolynomial.C
    ((compileCoefficients d (RationalCircuit.compile p).body).evalMap
      MvPolynomial.C MvPolynomial.X) (k,j)=_
  rw [CircuitFamily.parallel_correct,compileCoefficients_correct]
  rw [tail_correct MvPolynomial.C d _ _ _ MvPolynomial.X _
    (RegularTraceCircuit.scalarUnit _ (h k)) (by rfl)]
  rw [RegularTraceCircuit.arithmetic_series,RegularTraceCircuit.arithmetic_series]
  rfl

#print axioms tail_cost
#print axioms tail_correct
#print axioms compile_cost
#print axioms compile_correct

end Paper7.SharedRegularPorts
