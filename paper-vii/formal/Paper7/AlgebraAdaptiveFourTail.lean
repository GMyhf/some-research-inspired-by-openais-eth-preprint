import Paper7.AlgebraAdaptiveFourMean

/-! Chebyshev and Markov on one common permutation/independent-mark law. -/
namespace Paper7.AdaptiveFour
open Finset MainAverage DrawLaw TourSampling SourceFourChoices SourceFourMoments SourceFourConcentration
open scoped Classical BigOperators
variable {N k : ℕ} {Q : Type} [Fintype Q]

theorem indicator_ge (P : Prop) [Decidable P] : (0:ℚ) ≤ indicator P := by unfold indicator;split <;> norm_num

theorem markov (Z : Equiv.Perm (Fin N) → (Fin k → Choice) → ℚ)
    (nonnegative : ∀ σ m, 0≤Z σ m) (r : ℚ) (positive : 0<r) :
    law (fun σ m=>indicator (r≤Z σ m))≤law Z/r := by
  have point (σ : Equiv.Perm (Fin N)) (m : Fin k → Choice) :
      r*indicator (r≤Z σ m)≤Z σ m := by
    unfold indicator
    split
    · simpa only [mul_one] using ‹r≤Z σ m›
    · simpa only [mul_zero] using nonnegative σ m
  have h := monotone point
  rw [scale] at h
  exact (le_div_iff₀ positive).mpr (by simpa only [mul_comm] using h)

theorem joint (large : 8≤N) (fit : 4*k≤N)
    (f : Q → (End4 ↪ Fin N) → Choice → ℚ) (bound : ∀ q p o, |f q p o|≤1)
    (r : Q → ℚ) (positive : ∀ q, 0<r q)
    (Z : Equiv.Perm (Fin N) → (Fin k → Choice) → ℚ) (nonnegative : ∀ σ m, 0≤Z σ m)
    (z : ℚ) (zp : 0<z)
    (room : (∑ q,33*k/(r q)^2)+law Z/z<1) :
    ∃ σ : Equiv.Perm (Fin N), ∃ m : Fin k → Choice,
      (∀ q, |total fit (f q) σ m-k*mean (localMean (f q))|<r q) ∧ Z σ m<z := by
  by_contra! none
  let event (q : Q) (σ : Equiv.Perm (Fin N)) (m : Fin k → Choice) :=
    indicator (r q≤|total fit (f q) σ m-k*mean (localMean (f q))|)
  let bad (σ : Equiv.Perm (Fin N)) (m : Fin k → Choice) := indicator (z≤Z σ m)
  have all (σ : Equiv.Perm (Fin N)) (m : Fin k → Choice) :
      1≤(∑ q,event q σ m)+bad σ m := by
    have eventge (q : Q) : 0≤event q σ m := by
      dsimp only [event]
      unfold indicator
      split <;> norm_num
    have sumge : (0:ℚ)≤∑ q,event q σ m := sum_nonneg (fun q _=>eventge q)
    have badge : (0:ℚ)≤bad σ m := by
      dsimp only [bad]
      unfold indicator
      split <;> norm_num
    by_cases hb : z≤Z σ m
    · have one : bad σ m=1 := if_pos hb
      rw [one]
      linarith only [sumge]
    · have notall : ¬∀ q, |total fit (f q) σ m-k*mean (localMean (f q))|<r q :=
        fun h=>hb (none σ m h)
      obtain ⟨q,hq⟩ := Classical.not_forall.mp notall
      have one : event q σ m=1 := if_pos (le_of_not_gt hq)
      have hs := single_le_sum (s:=univ) (f:=fun q=>event q σ m)
        (fun q _=>eventge q) (mem_univ q)
      dsimp only at hs
      rw [one] at hs
      linarith only [hs,badge]
  have h := monotone all
  rw [constant,SourceFourMoments.add,SourceFourMoments.sum] at h
  have combined := add_le_add
    (sum_le_sum (s:=univ) (fun q _=>tail large fit (f q) (bound q) (r q) (positive q)))
    (markov Z nonnegative z zp)
  exact room.not_ge (h.trans combined)

def rejectedTotal (fit : 4*k≤N) (B : Finset (Arrow (Fin N)))
    (σ : Equiv.Perm (Fin N)) (m : Fin k → Choice) : ℚ :=
  total fit (fun p _=>rejected B p) σ m

theorem rejected_nonnegative (fit : 4*k≤N) (B : Finset (Arrow (Fin N)))
    (σ : Equiv.Perm (Fin N)) (m : Fin k → Choice) : 0≤rejectedTotal fit B σ m := by
  unfold rejectedTotal total
  apply sum_nonneg
  intro i _
  dsimp only [observation]
  unfold rejected indicator
  split <;> norm_num

theorem rejected_average (fit : 4*k≤N) (B : Finset (Arrow (Fin N))) :
    law (rejectedTotal fit B)=k*mean (rejected B) := by
  change law (total fit (fun p (_:Choice)=>rejected B p))=_
  rw [mean_total]
  change k*mean (fun p=>mean (fun _ : Choice=>rejected B p))=_
  simp only [mean_const]

#print axioms markov
#print axioms joint
#print axioms rejected_average
end Paper7.AdaptiveFour
