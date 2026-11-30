import Paper7.HomogeneousCompilation
import Paper7.FiniteArithmetic

/-! Compile polynomial-valued arithmetic expressions on scalar marker
inputs to actual division-free scalar circuits. Each child coefficient row
is shared across every parent convolution position. Constants are rational
polynomials and only their requested scalar coefficients enter the circuit. -/

namespace Paper7.MainScalar
open scoped BigOperators Polynomial
open TreeDescent HomogeneousCompilation FiniteArithmetic Polynomial

variable {I J:Type} {A:Type} [CommRing A]

def pairExpr (d:ℕ) (op:Op) (k:Fin (d+1)) : Expr ℚ (Fin (d+1) ⊕ Fin (d+1)) :=
  match op with
  | .add => .binary .add (.atom (.inl (.inl k))) (.atom (.inl (.inr k)))
  | .mul => sumExpr (k.val+1) (fun j => .binary .mul
    (.atom (.inl (.inl (convolutionLeft k j)))) (.atom (.inl (.inr (convolutionRight k j)))))

theorem pair_cost (d:ℕ) (op:Op) (k:Fin (d+1)) : (pairExpr d op k).ops≤2*(d+1) := by
  cases op <;> simp [pairExpr,Expr.ops,sumExpr_ops] <;> omega

theorem pair_eval (f:ℚ→+*A) (d:ℕ) (op:Op) (k:Fin (d+1)) (a b:A[X]) :
    (pairExpr d op k).evalMap f (Sum.elim (fun j => a.coeff j.val) (fun j => b.coeff j.val)) =
      (op.eval a b).coeff k.val := by
  cases op with
  | add => simp [pairExpr,Expr.evalMap,Wire.evalMap,Op.eval]
  | mul =>
    simp only [pairExpr,sumExpr_evalMap,Expr.evalMap,Wire.evalMap,Op.eval,convolutionLeft,convolutionRight,
      Sum.elim_inl,Sum.elim_inr,coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l r => a.coeff l*b.coeff r)]
    exact Fin.sum_univ_eq_sum_range (fun z : ℕ => a.coeff z*b.coeff (k.val-z)) _

noncomputable def lower (d:ℕ) : Expr ℚ[X] I→Circuit ℚ I (Fin (d+1))
  | .atom (.inl i) => .wiring (fun j => if j.val=0 then .inl i else .inr 0)
  | .atom (.inr c) => .wiring (fun j => .inr (c.coeff j.val))
  | .binary op a b => .seq (.par (lower d a) (lower d b))
      (.bundle (fun j => (pairExpr d op j).compile))

theorem lower_cost (d:ℕ) (e:Expr ℚ[X] I) : (lower d e).gates≤2*(d+1)^2*e.ops := by
  induction e with
  | atom v => cases v <;> simp [lower,Circuit.gates,Expr.ops]
  | binary op a b ha hb =>
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j (_:j∈(Finset.univ : Finset (Fin (d+1)))) => pair_cost d op j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    simp only [lower,Circuit.gates,Expr.compile_ops,Expr.ops]
    nlinarith only [h,ha,hb]

theorem lower_eval (f:ℚ→+*A) (d:ℕ) (e:Expr ℚ[X] I) (x:I→A) (k:Fin (d+1)) :
    (lower d e).evalMap f x k=(e.evalMap (mapRingHom f) (fun i => C (x i))).coeff k.val := by
  induction e generalizing k with
  | atom v =>
    cases v with
    | inl i =>
      by_cases z:k=0
      · subst k; simp [lower,Circuit.evalMap,Expr.evalMap,Wire.evalMap,coeff_C]
      · have zval : k.val≠0 := fun h => z (Fin.ext h)
        simp [lower,Circuit.evalMap,Expr.evalMap,Wire.evalMap,coeff_C,z,zval]
    | inr c => simp [lower,Circuit.evalMap,Expr.evalMap,Wire.evalMap]
  | binary op a b ha hb =>
    change (pairExpr d op k).compile.evalMap f (Sum.elim ((lower d a).evalMap f x) ((lower d b).evalMap f x)) ()=_
    rw [expr_compile,funext ha,funext hb]
    exact pair_eval f d op k _ _

theorem finiteSum_map {R S:Type} [CommRing R] [CommRing S] [Fintype J] (f:R→+*S) (e:J→Expr R I) (x:I→S) :
    (finiteSum e).evalMap f x=∑j,(e j).evalMap f x := by
  rw [finiteSum,sumExpr_evalMap]
  exact (Fintype.equivFin J).symm.sum_comp (fun j => (e j).evalMap f x)

theorem finiteProd_map {R S:Type} [CommRing R] [CommRing S] [Fintype J] (f:R→+*S) (e:J→Expr R I) (x:I→S) :
    (finiteProd e).evalMap f x=∏j,(e j).evalMap f x := by
  have step (n:ℕ) (g:Fin n→Expr R I) : (prodExpr n g).evalMap f x=∏j,(g j).evalMap f x := by
    induction n with
    | zero => simp [prodExpr,Expr.evalMap,Wire.evalMap]
    | succ n ih => simp [prodExpr,Expr.evalMap,Op.eval,Fin.prod_univ_succ,ih]
  rw [finiteProd,step]
  exact (Fintype.equivFin J).symm.prod_comp (fun j => (e j).evalMap f x)

end Paper7.MainScalar

#print axioms Paper7.MainScalar.lower_cost
#print axioms Paper7.MainScalar.lower_eval
