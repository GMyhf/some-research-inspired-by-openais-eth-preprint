import SharpFixedDensityEndpoint
import T2SmallInputs
import T2CanonicalDispatch

set_option autoImplicit false
noncomputable section
namespace SharpETH.Ordinary
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpETH.Fixed SharpETH.Fixed.CanonicalDispatch SharpETH.Fixed.CodeNormalization
open SharpETH.Fixed.ConcreteNative

/-- Density cap supplied uniformly to the one fixed clause routine, not
to a differently selected routine on each input. -/
def clauseCap (i : CanonicalDispatch.Input) : ℝ :=
  if i.n < 20 then ((2^38 : Nat) : ℝ) else (officialDensity i.n : ℝ)

theorem chosen_clause_cap (i : CanonicalDispatch.Input) (chosen : totalSparse i.n i.rows.length = true) :
    easyRows i.rows = false → (i.F.card : ℝ) ≤ clauseCap i * i.n := by
  intro hard
  by_cases h : i.n < 20
  · simpa only [clauseCap,if_pos h] using finite_small_clause_density i h hard
  · have take : i.rows.length ≤ i.n * officialDensity i.n := by
      simpa [totalSparse,officialSparse,h] using chosen
    have c : i.F.card ≤ i.rows.length := by
      have full := CodeNormalization.ordered_complete i.exactRows
      classical
      have e : (CodeNormalization.orderedClauses i.exactRows).toFinset = Finset.univ := by
        ext v
        simp [full]
      have card : i.F.card ≤ (CodeNormalization.orderedClauses i.exactRows).length := by
        rw [← Fintype.card_coe, ← Finset.card_univ, ← e]
        exact List.toFinset_card_le _
      simpa [CodeNormalization.orderedClauses] using card
    have cs := c.trans take
    rw [clauseCap,if_neg h,mul_comm]
    exact_mod_cast cs

#print axioms chosen_clause_cap
end SharpETH.Ordinary



