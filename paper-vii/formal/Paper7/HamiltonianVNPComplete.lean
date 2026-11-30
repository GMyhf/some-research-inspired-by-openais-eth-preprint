import Paper7.HamiltonianArithmeticFamily
import Paper7.HamiltonianProjectionMembership
import Paper7.BooleanSelectors

/-! Valiant's standard complete directed Hamiltonian polynomial over every
field is VNP-complete under admissible polynomial projections. The proof
uses the actual shared arithmetic witness, all Boolean witnesses, genuine
literal-weight CNFs and the explicitly weighted Hamiltonian gadget. -/
noncomputable section
namespace Paper7.HamiltonianCompleteness
open HamiltonianBooleanWeights HamiltonianWeights MvPolynomial TreeDescent AlgebraicFamilies HamiltonianUniversal
open scoped BigOperators Classical
variable {K:Type} [Field K]

theorem substitute {I J:Type} (c:Circuit K (I⊕J) Unit) (y:J→Bool):
    bitMap y (c.evalMap C X ())=c.evalMap C (Sum.elim X (fun j=>C (BooleanSection.bitValue (y j)))) ():=by
  rw [BooleanSelectors.map_eval]
  have h:(bitMap (I:=I) (K:=K) y).comp C=C:=by ext x;simp [bitMap]
  have v:(bitMap (I:=I) (K:=K) y)∘X=Sum.elim X (fun j=>C (BooleanSection.bitValue (y j))):=by
    funext j;simp [bitMap]
  rw [h,v]

def witness {f:Family K} (w:Witness f) (good:w.Valid):Projection f (HC K):=by
  let src:=fun n=>(w.circuit n).evalMap C X ()
  let g:=formalFamily f w.Aux src
  let old:CNFWitness g:=arithmetic (g:=g) w.circuit good.2.1 good.2.2.1 (fun _=>rfl)
  refine family (summation (p:=src) old good.1 ?_)
  intro n;rw [←good.2.2.2 n];apply Finset.sum_congr rfl;intro y _;exact substitute _ y

theorem complete:Complete (HC K):=by
  refine ⟨HamiltonianMembership.member,?_⟩;intro f yes
  obtain ⟨w,good⟩:=yes.2;exact ⟨witness w good⟩

theorem uniform_verifier_complete:Complete (VerifierFamilies.E K):=universal_complete complete

theorem all_verifiers:UniversalProjection.AllVerifierSoft K↔Equality K:=all_verifiers_equality complete

end Paper7.HamiltonianCompleteness
#print axioms Paper7.HamiltonianCompleteness.witness
#print axioms Paper7.HamiltonianCompleteness.complete
#print axioms Paper7.HamiltonianCompleteness.uniform_verifier_complete
#print axioms Paper7.HamiltonianCompleteness.all_verifiers
