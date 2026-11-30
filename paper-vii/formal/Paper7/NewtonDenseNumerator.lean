import Paper7.NewtonDensePowers

/-! The dense numerator sums products of the previously computed univariate
wires. Mixed-radix enumeration uses quotient and remainder at each axis. -/

namespace Paper7.DenseNewton

open Paper7.TreeDescent Paper7.HomogeneousCompilation Paper7.FinitePrecision
open scoped BigOperators

def linear : (ns : List ℕ) → Point ns ≃ Fin ns.prod
  | [] =>
    { toFun := fun _ => ⟨0, by decide⟩
      invFun := fun _ => ()
      left_inv := fun x => by cases x; rfl
      right_inv := fun i => Fin.ext (by change 0 = i.val; have hi := i.isLt; change i.val < 1 at hi; omega) }
  | n :: ns => (Equiv.prodCongr (Equiv.refl (Fin n)) (linear ns)).trans finProdFinEquiv

def node (r : ℕ) (n : Fin r → ℕ) : Fin (shape r n).prod ≃ Box n :=
  (linear (shape r n)).symm.trans (address r n)

def termExpr (r : ℕ) (n : Fin r → ℕ) (b : Box n → ℤ) (k : Box n) : Expr ℤ (Pins r n) :=
  .binary .mul (.atom (.inr (b k)))
    (FiniteArithmetic.prodExpr r (fun i => .atom (.inl (pin r n i (k i).castSucc))))

def numerator (r : ℕ) (n : Fin r → ℕ) (b : Box n → ℤ) : Circuit ℤ (Fin r) Unit :=
  .seq (panels r n) ((sumExpr (shape r n).prod (fun i => termExpr r n b (node r n i))).compile)

theorem numerator_gates (r : ℕ) (n : Fin r → ℕ) (b : Box n → ℤ) :
    (numerator r n b).gates = 2*(∑ i, n i)+(r+2)*(∏ i, n i) := by
  simp [numerator, Circuit.gates, panels_gates, termExpr, sumExpr_ops, FiniteArithmetic.prodExpr_ops,
    Expr.ops, (shape_size r n).1]
  ring

theorem product_eval [CommRing R] (φ : ℤ →+* R) (x : I → R) (r : ℕ) (e : Fin r → Expr ℤ I) :
    (FiniteArithmetic.prodExpr r e).evalMap φ x = ∏ i, (e i).evalMap φ x := by
  induction r with
  | zero => simp [FiniteArithmetic.prodExpr, Expr.evalMap, Wire.evalMap]
  | succ r ih => simp [FiniteArithmetic.prodExpr, Expr.evalMap, Op.eval, ih, Fin.prod_univ_succ]

theorem numerator_value [CommRing R] (φ : ℤ →+* R) (r : ℕ) (n : Fin r → ℕ)
    (b : Box n → ℤ) (x : Fin r → R) :
    (numerator r n b).evalMap φ x () =
      ∑ k : Box n, φ (b k) * ∏ i, ∏ j ∈ Finset.range (k i).val, (x i-(j:R)) := by
  simp only [numerator, Circuit.evalMap, expr_compile, sumExpr_evalMap, termExpr, Expr.evalMap,
    Op.eval, Wire.evalMap, Sum.elim_inr, product_eval, Sum.elim_inl, panels_value]
  exact (node r n).sum_comp (fun k : Box n => φ (b k) * ∏ i, ∏ j ∈ Finset.range (k i).val, (x i-(j:R)))

noncomputable def polynomial (r : ℕ) (n : Fin r → ℕ) (b : Box n → ℤ) :
    MvPolynomial (Fin r) ℤ :=
  ∑ k : Box n, MvPolynomial.C (b k)*fallingPolynomial k

theorem falling_degree (r : ℕ) (n : Fin r → ℕ) (k : Box n) :
    (fallingPolynomial k).totalDegree ≤ ∑ i, (k i).val := by
  apply (MvPolynomial.totalDegree_finset_prod _ _).trans
  apply Finset.sum_le_sum
  intro i _
  induction (k i).val with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_natCast]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have hx := MvPolynomial.totalDegree_sub_C_le (MvPolynomial.X (R:=ℤ) i) (j:ℤ)
    simp only [map_natCast] at hx
    rw [MvPolynomial.totalDegree_X] at hx
    omega

theorem polynomial_degree (r : ℕ) (n : Fin r → ℕ) (b : Box n → ℤ) :
    (polynomial r n b).totalDegree ≤ ∑ i, (n i-1) := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (falling_degree r n k).trans (Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (k i).isLt)

theorem numerator_polynomial (r : ℕ) (n : Fin r → ℕ) (b : Box n → ℤ) (x : Fin r → ℤ) :
    (numerator r n b).evalMap (RingHom.id ℤ) x () = MvPolynomial.eval x (polynomial r n b) := by
  rw [numerator_value]
  simp only [polynomial, map_sum, map_mul, MvPolynomial.eval_C, RingHom.id_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  unfold fallingPolynomial
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← descPochhammer_eval_eq_prod_range]
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℤ := by ext z; simp
  rw [hc, MvPolynomial.eval_X]
  rfl

end Paper7.DenseNewton

#print axioms Paper7.DenseNewton.numerator_gates
#print axioms Paper7.DenseNewton.numerator_polynomial
#print axioms Paper7.DenseNewton.polynomial_degree
