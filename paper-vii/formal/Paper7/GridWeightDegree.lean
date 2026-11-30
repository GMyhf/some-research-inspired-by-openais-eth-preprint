import Paper7.PortWeightDegree

namespace Paper7.GridWeightDegree

open MvPolynomial PortPolynomial DefinitionalCNF PortWeightDegree
open scoped BigOperators Classical

variable {A V J E R : Type} [Fintype A] [Fintype V] [CommRing R]

theorem embedded_constant (P : Polynomial R) (e : E) :
    (commAlgEquiv R E J) (UnivariatePort.embed e (Polynomial.map (C : R →+* MvPolynomial J R) P))=
      C (UnivariatePort.embed e P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add,map_add,hp,hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [Polynomial.map_mul,Polynomial.map_pow]

theorem left_map (b : Bool) :
    GridDualPair.left (R:=MvPolynomial J R) b=
      Polynomial.map C (GridDualPair.left (R:=R) b) := by
  cases b <;> simp [GridDualPair.left]

theorem right_map [Nontrivial R] {k : ℕ} (node : Fin k → R) (b : Bool) :
    GridDualPair.right (GridInterpolation.vanishing (fun i => (C (node i) : MvPolynomial J R))) b=
      Polynomial.map C (GridDualPair.right (GridInterpolation.vanishing node) b) := by
  have hc : (GridInterpolation.vanishing (fun i => (C (node i) : MvPolynomial J R))).coeff (k-1)=
      C ((GridInterpolation.vanishing node).coeff (k-1)) := by
    rw [← PortSymbolic.vanishing_map C node,Polynomial.coeff_map]
  cases b <;> simp [GridDualPair.right,GridInterpolation.vanishing_degree,hc]

variable [Nontrivial R] (F : CNF V)

theorem grid {k : ℕ} (node : Fin k → R) (mark : A → V) (put : A → J)
    (hp : Function.Injective put) (j : J) :
    ((commAlgEquiv R (CNFCloning.Position F) J)
      (GridNetwork.polynomial (fun i => C (node i)) (CNFCloning.owner F) (CNFPortNetwork.clauseEnd F)
        (WireCopies.table (CNFCloning.owner F) (WeightedInjection.weights mark
          (fun a => (X (put a) : MvPolynomial J R)))) (CNFPortNetwork.clauseTable F))).degreeOf j≤1 := by
  let q := (commAlgEquiv R (CNFCloning.Position F) J).toRingHom
  have hlb (e : CNFCloning.Position F) (b : Bool) :
      (q (UnivariatePort.embed e (GridDualPair.left b))).degreeOf j=0 := by
    change ((commAlgEquiv R (CNFCloning.Position F) J)
      (UnivariatePort.embed e (GridDualPair.left b))).degreeOf j=0
    rw [left_map,embedded_constant,degreeOf_C]
  have hrb (e : CNFCloning.Position F) (b : Bool) :
      (q (UnivariatePort.embed e (GridDualPair.right
        (GridInterpolation.vanishing (fun i => C (node i))) b))).degreeOf j=0 := by
    change ((commAlgEquiv R (CNFCloning.Position F) J)
      (UnivariatePort.embed e (GridDualPair.right
        (GridInterpolation.vanishing (fun i => C (node i))) b))).degreeOf j=0
    rw [right_map,embedded_constant,degreeOf_C]
  change (q (GridNetwork.polynomial _ _ _ _ _)).degreeOf j≤1
  rw [GridNetwork.polynomial,map_mul]
  apply (degreeOf_mul_le ..).trans
  have hl := side q (CNFCloning.owner F)
    (fun v b => C (WireCopies.table (CNFCloning.owner F)
      (WeightedInjection.weights mark (fun a => (X (put a) : MvPolynomial J R))) v b))
    (fun e b => UnivariatePort.embed e (GridDualPair.left b)) j (budget mark put j) ?_ hlb
  · have hr := side q (CNFPortNetwork.clauseEnd F)
      (fun c b => C (CNFPortNetwork.clauseTable (R:=MvPolynomial J R) F c b))
      (fun e b => UnivariatePort.embed e (GridDualPair.right
        (GridInterpolation.vanishing (fun i => C (node i))) b)) j (fun _ => 0) ?_ hrb
    · have hs := budget_sum mark put hp j
      simp only [Finset.sum_const_zero] at hr
      omega
    · intro c b
      change (q (C (CNFPortNetwork.clauseTable (R:=MvPolynomial J R) F c b))).degreeOf j≤0
      unfold CNFPortNetwork.clauseTable
      split_ifs
      · simp only [map_one]
        simp only [← C_1,degreeOf_C,le_refl]
      · simp
  · intro v b
    apply (swapped_constant (E:=CNFCloning.Position F) _ j).trans
    rw [WireCopies.table]
    apply (degreeOf_sum_le j Finset.univ _).trans
    apply Finset.sup_le
    intro a _
    split_ifs
    · exact weights mark put j v a
    · simp

#print axioms embedded_constant
#print axioms right_map
#print axioms grid

end Paper7.GridWeightDegree
