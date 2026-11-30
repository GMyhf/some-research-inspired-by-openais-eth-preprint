import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The deterministic sign-maximization core of the common-cut orientation.
Probability estimates, source ownership, and the final rank comparison are
proved in the paper, not by this module. -/

namespace NativeComplexity.Orientation

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

def boolSign (b : Bool) : ℝ := if b then 1 else -1

theorem boolSign_sq (b : Bool) : (boolSign b)^2 = 1 := by
  cases b <;> norm_num [boolSign]

theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

def signedSum (v : I → J → ℝ) (σ : I → Bool) (j : J) : ℝ :=
  ∑ i, boolSign (σ i) * v i j

def energy (v : J → ℝ) : ℝ := ∑ j, (v j)^2

def dot (v w : J → ℝ) : ℝ := ∑ j, v j * w j

def flip [DecidableEq I] (σ : I → Bool) (i : I) (t : I) : Bool :=
  if t = i then !(σ t) else σ t

omit [Fintype J] in
theorem signedSum_flip [DecidableEq I] (v : I → J → ℝ)
    (σ : I → Bool) (i : I) (j : J) :
    signedSum v (flip σ i) j = signedSum v σ j - 2 * boolSign (σ i) * v i j := by
  classical
  calc
    signedSum v (flip σ i) j =
        ∑ t, (boolSign (σ t) * v t j -
          if t = i then 2 * boolSign (σ i) * v i j else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t = i
      · subst t
        simp [flip, boolSign_not]
        ring
      · simp [flip, h]
    _ = signedSum v σ j - 2 * boolSign (σ i) * v i j := by
      simp [Finset.sum_sub_distrib, signedSum]

theorem energy_sub_two (s v : J → ℝ) (d : ℝ) (hd : d^2 = 1) :
    energy (fun j => s j - 2*d*v j) =
      energy s - 4*d*dot s v + 4*energy v := by
  classical
  calc
    energy (fun j => s j - 2*d*v j) =
        ∑ j, ((s j)^2 - 4*d*(s j*v j) + 4*(v j)^2) := by
      apply Finset.sum_congr rfl
      intro j _
      ring_nf
      rw [hd]
      ring
    _ = energy s - 4*d*dot s v + 4*energy v := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, energy, dot]

theorem no_improving_flip (s v : J → ℝ) (d : ℝ) (hd : d^2 = 1)
    (h : energy (fun j => s j - 2*d*v j) ≤ energy s) :
    energy v ≤ d * dot s v := by
  rw [energy_sub_two s v d hd] at h
  linarith

theorem exists_simultaneous_signs (v : I → J → ℝ) :
    ∃ σ : I → Bool, ∀ i,
      energy (v i) ≤ boolSign (σ i) * dot (signedSum v σ) (v i) := by
  classical
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (I → Bool)) (fun τ => energy (signedSum v τ))
    Finset.univ_nonempty
  refine ⟨σ, ?_⟩
  intro i
  have h := hmax (flip σ i) (Finset.mem_univ _)
  have heq : signedSum v (flip σ i) =
      (fun j => signedSum v σ j - 2 * boolSign (σ i) * v i j) := by
    funext j
    exact signedSum_flip v σ i j
  rw [heq] at h
  exact no_improving_flip (signedSum v σ) (v i) _ (boolSign_sq (σ i)) h

#print axioms boolSign_sq
#print axioms boolSign_not
#print axioms signedSum_flip
#print axioms energy_sub_two
#print axioms no_improving_flip
#print axioms exists_simultaneous_signs

end NativeComplexity.Orientation
