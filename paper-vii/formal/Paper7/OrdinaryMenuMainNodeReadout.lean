import Paper7.MainReconstruction
import Paper7.AlgebraJetEntrances

/-! Move the original signed deletion sum through a public linear readout.
Each admissible correction retains one complete measurement scan and the
same Taylor order. The quotient is used only to justify its coefficients. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.MainNodeReadout
open MainGroups MainReconstruction Polynomial
open scoped Classical BigOperators Polynomial

variable {V F R : Type} [Fintype V] [DecidableEq V] [Fintype F]
  [CommRing R] [Algebra ℚ R] {I : F→Type}
  (L : Layout V F) (q : ℕ) (row : (Σf,I f)→V→ℚ[X]) (t : ℚ)
  (kernel : ValidKernel L row t) (φ : (f:F)→MvPolynomial (I f) R)
  (weight : V→Bool→R)

def polynomial : R[X] :=
  ∑E∈Finset.univ.filter (fun E : Finset V=>E.card≤q),∑D∈E.powerset,
    C ((-1:R)^D.card)*MainGroups.scan L row t φ weight E (E\D)

include kernel in
theorem quotient :
    MainReconstruction.node L q row t φ weight=
      takeJet (q+1) (polynomial L q row t φ weight) := by
  simp only [MainReconstruction.node,polynomial,map_sum,map_mul,
    run_eq L _ row t kernel]

include kernel in
theorem weighted (read : Fin (q+1)→R) :
    (∑j,read j*readJet (q+1) j (MainReconstruction.node L q row t φ weight))=
      ∑E∈Finset.univ.filter (fun E : Finset V=>E.card≤q),∑D∈E.powerset,
        JetEntrances.read (fun j=>read j*((-1:R)^D.card))
          (MainGroups.scan L row t φ weight E (E\D)) := by
  rw [quotient L q row t kernel φ weight]
  simp only [read_take,polynomial,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,
    Finset.mul_sum,JetEntrances.read]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E hE
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro D hD
  apply Finset.sum_congr rfl
  intro j hj
  exact (mul_assoc _ _ _).symm

end Paper7.OrdinaryMenuCore.Padded.MainNodeReadout
#print axioms Paper7.OrdinaryMenuCore.Padded.MainNodeReadout.quotient
#print axioms Paper7.OrdinaryMenuCore.Padded.MainNodeReadout.weighted
