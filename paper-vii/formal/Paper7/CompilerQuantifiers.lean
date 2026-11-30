import Paper7.HamiltonianUniversal
import Paper7.UniversalPinned

namespace Paper7.CompilerQuantifiers

open TreeDescent HomogeneousCompilation AlgebraicFamilies VerifierFamilies

variable {I K : Type} [Field K]

/-- Pointwise arithmetic circuits may choose a different ground-field
constant for every input. This property holds for every function. -/
theorem pointwise_zero_cost (f : (I → K) → K) (x : I → K) :
    ∃ c : Circuit K I Unit,c.gates=0 ∧ c.evalMap (RingHom.id K) x ()=f x :=
  ⟨.wiring (fun _ => .inr (f x)),rfl,rfl⟩

theorem universal_common_circuit_iff
    (classical_HC_completeness : Complete (HamiltonianUniversal.HC K)) :
    (∃ c : ∀ s,Circuit K ((E K).Var s) Unit,
      PolynomialBounds.Bounded (fun s => (c s).gates) ∧
      ∀ s,(c s).evalMap MvPolynomial.C MvPolynomial.X ()=(E K).polynomial s) ↔ Equality K := by
  have hp : PFamily (E K) := E_in_VNP.1
  constructor
  · intro h
    exact (HamiltonianUniversal.universal_equality classical_HC_completeness).mp ⟨hp,h⟩
  · intro h
    exact ((HamiltonianUniversal.universal_equality classical_HC_completeness).mpr h).2

theorem pinned_counts_do_not_force_common
    (classical_HC_completeness : Complete (HamiltonianUniversal.HC K))
    (separation : ¬ Equality K) :
    (∀ s (x : UniversalExecution.Input s → Bool),
      Nat.card {y : UniversalExecution.Input s⊕Fin (UniversalOutput.verifier s).length → Bool //
        DefinitionalCNF.Holds (UniversalPinned.formula s x) y}=
        if (UniversalOutput.verifier s).eval x then 1 else 0) ∧
      ¬VP (E K) := by
  refine ⟨UniversalPinned.actual_count,?_⟩
  intro h
  exact separation ((HamiltonianUniversal.universal_equality classical_HC_completeness).mp h)

#print axioms pointwise_zero_cost
#print axioms universal_common_circuit_iff
#print axioms pinned_counts_do_not_force_common

end Paper7.CompilerQuantifiers
