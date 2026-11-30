import Paper7.SynthesisCanonicalFamily
import Paper7.HamiltonianVNPComplete

/-! The original nonuniform canonical-formalizer obstruction, with the
standard complete Hamiltonian polynomial and its completeness established
in the same kernel dependency chain. -/
noncomputable section
namespace Paper7.Synthesis.CanonicalCycle
open AlgebraicFamilies HamiltonianUniversal TreeDescent PermanentEncoding MvPolynomial
open scoped Classical
variable {K:Type} [Field K]

theorem equality (c:∀j,Circuit K (Edge (HCSwitch.loopless (j+2))) Unit)
    (small:PolynomialBounds.Bounded (fun j=>(c j).gates))
    (multi:∀j e,((c j).evalMap C X ()).degreeOf e≤1)
    (correct:∀j (x:Edge (HCSwitch.loopless (j+2))→Bool),eval (fun e=>if x e then (1:K) else 0)
      ((c j).evalMap C X ())=(count (HCSwitch.loopless (j+2)) 0 x:K)):
    Equality K:=(complete_iff_equality HamiltonianCompleteness.complete).mp (vp c small multi correct)

end Paper7.Synthesis.CanonicalCycle
#print axioms Paper7.Synthesis.CanonicalCycle.equality
