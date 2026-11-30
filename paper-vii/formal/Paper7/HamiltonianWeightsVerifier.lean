import Paper7.HamiltonianWeightsFamily
import Paper7.CNFRenumber

/-! A polynomial Boolean verifier with variable-or-constant literal
weights projects to the standard HC, including auxiliary-gate weights 1. -/
noncomputable section
namespace Paper7.HamiltonianWeights
open DefinitionalCNF TreeDescent MvPolynomial AlgebraicFamilies PolynomialBounds VerifierFamilies
open scoped BigOperators Classical
variable {K I J:Type} [Field K] [Fintype I]

abbrev clauses (c:TruthComposition.Circuit I):=TruthCNF.withOutput c.body c.output
abbrev names_ (c:TruthComposition.Circuit I):=Fintype.equivFin (I⊕Fin c.length)
def extended (c:TruthComposition.Circuit I) (u:I→Bool→Wire K J):(I⊕Fin c.length)→Bool→Wire K J:=
  Sum.elim u (fun _ _=>.inr 1)

theorem verifier_value (c:TruthComposition.Circuit I) (u:I→Bool→Wire K J):
    (∑x:{x//Holds (rename (names_ c) (clauses c)) x},
      ∏v,Wire.evalMap C X (extended c u ((names_ c).symm v) (x.val v)))=
      VerifierSoft.count c.eval (fun i b=>Wire.evalMap C X (u i b)):=by
  trans ∑x:{x//Holds (clauses c) x},∏v,Wire.evalMap C X (extended c u v (x.val v))
  · convert CNFRenumber.weighted (clauses c) (names_ c) (fun v b=>Wire.evalMap C X (extended c u v b)) using 1 <;> apply Finset.sum_congr <;> first |ext x;simp |intro _ _;rfl
  rw [←VerifierSoft.models c]
  apply Finset.sum_congr rfl;intro x _
  rw [Fintype.prod_sum_type];simp [extended,Wire.evalMap]

def verifier {f:Family K} (v:BooleanFamily) (poly:v.Polynomial)
    (u:∀n,v.Var n→Bool→Wire K (f.Var n))
    (correct:∀n,VerifierSoft.count (v.circuit n).eval (fun i b=>Wire.evalMap C X (u n i b))=f.polynomial n):
    CNFWitness f where
  count n:=Fintype.card (v.Var n⊕Fin (v.circuit n).length)
  formula n:=rename (names_ (v.circuit n)) (clauses (v.circuit n))
  weight n i:=extended (v.circuit n) (u n) ((names_ (v.circuit n)).symm i)
  var_bound:=by simpa only [Fintype.card_sum,Fintype.card_fin] using add poly.1 poly.2
  clauses:=by
    apply PolynomialBounds.mono (g:=fun n=>4*(v.circuit n).length+1) _ (add (mul (const 4) poly.2) (const 1))
    intro n;rw [CNFRenumber.clauses];exact (TruthCNF.output_size ..).1
  occurrences:=by
    apply PolynomialBounds.mono (g:=fun n=>3*(4*(v.circuit n).length+1)) _ (mul (const 3) (add (mul (const 4) poly.2) (const 1)))
    intro n;unfold PermissionDiagonalOrder.total;rw [CNFRenumber.literals]
    have size:=TruthCNF.output_size (v.circuit n).body (v.circuit n).output
    exact (VerifierSoftDegree.literals_width (clauses _) size.2).trans (Nat.mul_le_mul_left _ size.1)
  exact_ n:=(verifier_value (v.circuit n) (u n)).trans (correct n)

def soft_to_HC (v:BooleanFamily) (small:v.Polynomial):Projection (soft (K:=K) v) (HamiltonianUniversal.HC K):=
  family (verifier v small (fun _ i b=>.inl (i,b)) (fun _=>rfl))
def universal_to_HC:Projection (E K) (HamiltonianUniversal.HC K):=soft_to_HC universal universal_polynomial

end Paper7.HamiltonianWeights
#print axioms Paper7.HamiltonianWeights.verifier
#print axioms Paper7.HamiltonianWeights.universal_to_HC
