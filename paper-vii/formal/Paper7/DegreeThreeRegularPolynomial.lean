import Paper7.DegreeThreeRegularWrittenWeights
import Paper7.HamiltonianPolynomial
import Mathlib.Algebra.MvPolynomial.Basic

/-! The substitution on the exact enlarged matrix identifies the two
Hamiltonian polynomials of Chapter 21 in their original definition. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular.Matrix
open scoped Classical BigOperators
variable {d:ℕ} {R:Type} [CommSemiring R]
def records (g:Fin d→Fin d→Bool):GlobalParityHamiltonianHard.Supported g≃HamiltonianPolynomial.Supported g where
  toFun q:=⟨⟨q.val,q.property.2⟩,q.property.1⟩
  invFun q:=⟨q.val.val,q.property,q.val.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
theorem cycle_sum (g:Fin d→Fin d→Bool) (w:Fin d→Fin d→R):
    HamiltonianPolynomial.polynomial g (fun e=>w e.1 e.2)=∑q:GlobalParityHamiltonianHard.Supported g,∏x,w x (q.val x):=by
  unfold HamiltonianPolynomial.polynomial
  apply Fintype.sum_equiv (records g).symm
  intro q;rfl
theorem original_polynomial (p:Inp) (live:p.T.Live) (w:Fin (old p).n→Fin (old p).n→R):
    HamiltonianPolynomial.polynomial (output p).edge (fun e=>writtenWeight p w e.1 e.2)=
      HamiltonianPolynomial.polynomial (old p).edge (fun e=>w e.1 e.2):=
  (cycle_sum _ _).trans ((written_polynomial p w live).trans (cycle_sum _ _).symm)

def indeterminate (p:Inp) (x y:Fin (old p).n):MvPolynomial (Fin (old p).n×Fin (old p).n) ℤ:=MvPolynomial.X (x,y)
theorem integral_polynomial (p:Inp) (live:p.T.Live):
    HamiltonianPolynomial.polynomial (output p).edge (fun e=>writtenWeight p (indeterminate p) e.1 e.2)=
      HamiltonianPolynomial.polynomial (old p).edge (fun e=>indeterminate p e.1 e.2):=
  original_polynomial p live (indeterminate p)
end Paper7.DegreeThreeHamiltonian.Regular.Matrix
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.original_polynomial
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.integral_polynomial
