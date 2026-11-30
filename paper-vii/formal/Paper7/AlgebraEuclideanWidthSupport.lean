import Paper7.AlgebraEuclideanSupply
import Paper7.AlgebraEuclideanGaussian

/-! Exact support of the original opposite-coordinate terminal set.
The statement keeps the existing site and Gaussian-peak definitions. -/

namespace Paper7.EuclideanGaussianBridge

open Finset
open scoped RealInnerProductSpace

variable (E : Type*) [Fintype E] [DecidableEq E]

/-- The actual terminal sites, including both ends of every original edge. -/
noncomputable def terminalSites : Finset (EuclideanCuts.Space E) := by
  classical
  exact Finset.univ.image (fun t : E × Bool => EuclideanCuts.site t.1 t.2)

variable [Nonempty E]

theorem terminalSites_nonempty : (terminalSites E).Nonempty := by
  classical
  exact Finset.univ_nonempty.image _

/-- The support function at the original terminal sites. -/
noncomputable def supportAt (u : EuclideanCuts.Space E) : ℝ :=
  (terminalSites E).sup' (terminalSites_nonempty E) (fun x => inner ℝ u x)

theorem supportAt_eq_peak (u : EuclideanCuts.Space E) :
    supportAt E u = EuclideanGaussian.peak E (fun e => u e) := by
  classical
  unfold supportAt terminalSites
  rw [Finset.sup'_image]
  unfold EuclideanGaussian.peak
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨e,b⟩ _
    have h := Finset.le_sup' (fun e : E => |u e|) (Finset.mem_univ e)
    cases b
    · simpa [EuclideanCuts.site, EuclideanSpace.inner_single_right] using
        (neg_le_abs (u e)).trans h
    · simpa [EuclideanCuts.site, EuclideanSpace.inner_single_right] using
        (le_abs_self (u e)).trans h
  · apply Finset.sup'_le
    intro e _
    by_cases h : 0 ≤ u e
    · have bound := Finset.le_sup'
        (fun t : E × Bool => inner ℝ u (EuclideanCuts.site t.1 t.2))
        (Finset.mem_univ (e,true))
      simpa [abs_of_nonneg h, EuclideanCuts.site, EuclideanSpace.inner_single_right] using bound
    · have bound := Finset.le_sup'
        (fun t : E × Bool => inner ℝ u (EuclideanCuts.site t.1 t.2))
        (Finset.mem_univ (e,false))
      simpa [abs_of_neg (lt_of_not_ge h), EuclideanCuts.site,
        EuclideanSpace.inner_single_right] using bound

theorem supportAt_toLp (x : E → ℝ) :
    supportAt E (WithLp.toLp 2 x) = EuclideanGaussian.peak E x := by
  simpa only [PiLp.toLp_apply] using supportAt_eq_peak E (WithLp.toLp 2 x)

#print axioms supportAt_eq_peak
#print axioms supportAt_toLp

end Paper7.EuclideanGaussianBridge
