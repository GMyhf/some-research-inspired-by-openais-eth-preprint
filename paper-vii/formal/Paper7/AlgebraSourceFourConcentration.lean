import Paper7.AlgebraSourceFourMoments
import Paper7.AlgebraSourceFourMean

/-! Chebyshev and the finite union bound for the original full collection
of random four-switches, with actual independent choices of one arc on
each of the two paths. -/
namespace Paper7.SourceFourConcentration
open Finset MainAverage DrawLaw TourSampling SourceFourChoices SourceFourMoments
open scoped Classical BigOperators

variable {N k : ℕ} {O Q : Type} [Fintype O] [Nonempty O] [Fintype Q]

def total (fit : 4*k ≤ N) (f : (End4 ↪ Fin N) → O → ℚ)
    (σ : Equiv.Perm (Fin N)) (m : Fin k → O) : ℚ := ∑ i, observation fit f i σ m

theorem mean_total (fit : 4*k ≤ N) (f : (End4 ↪ Fin N) → O → ℚ) :
    law (total fit f) = k * mean (localMean f) := by
  unfold total
  rw [SourceFourMoments.sum]
  simp only [expectation,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem tail (large : 8 ≤ N) (fit : 4*k ≤ N)
    (f : (End4 ↪ Fin N) → O → ℚ) (bound : ∀ p o, |f p o| ≤ 1)
    (r : ℚ) (positive : 0 < r) :
    law (fun σ m => indicator (r ≤ |total fit f σ m - k*mean (localMean f)|)) ≤ 33*k/r^2 := by
  let Y := fun σ m => total fit f σ m-k*mean (localMean f)
  have point (σ : Equiv.Perm (Fin N)) (m : Fin k → O) :
      r^2 * indicator (r ≤ |Y σ m|) ≤ (Y σ m)^2 := by
    unfold indicator
    split
    · rename_i h
      rw [mul_one]
      exact ((sq_le_sq₀ positive.le (abs_nonneg _)).mpr h).trans_eq (sq_abs _)
    · rw [mul_zero]; exact sq_nonneg _
  have h := monotone point
  rw [scale] at h
  apply (le_div_iff₀ (sq_pos_of_pos positive)).mpr
  rw [mul_comm]
  exact h.trans (variance large fit f bound)

theorem simultaneous (large : 8 ≤ N) (fit : 4*k ≤ N)
    (f : Q → (End4 ↪ Fin N) → O → ℚ) (bound : ∀ q p o, |f q p o| ≤ 1)
    (r : Q → ℚ) (positive : ∀ q, 0 < r q)
    (room : (∑ q, 33*k/(r q)^2) < 1) :
    ∃ σ : Equiv.Perm (Fin N), ∃ m : Fin k → O, ∀ q,
      |total fit (f q) σ m-k*mean (localMean (f q))| < r q := by
  by_contra! failure
  let event (q : Q) (σ : Equiv.Perm (Fin N)) (m : Fin k → O) :=
    indicator (r q ≤ |total fit (f q) σ m-k*mean (localMean (f q))|)
  have all (σ : Equiv.Perm (Fin N)) (m : Fin k → O) : 1 ≤ ∑ q, event q σ m := by
    obtain ⟨q,h⟩ := failure σ m
    have one : event q σ m=1 := if_pos h
    rw [←one]
    exact single_le_sum (f:=fun i => event i σ m)
      (fun i _ => by dsimp only [event,indicator];split <;> norm_num) (mem_univ q)
  have h := monotone all
  rw [constant,SourceFourMoments.sum] at h
  exact room.not_ge (h.trans (sum_le_sum (fun q _ => tail large fit (f q) (bound q) (r q) (positive q))))

theorem full_blocks (large : 320 ≤ N) (C : Q → Arrow (Fin N) → Bool)
    (balance : ∀ q, (1:ℚ)/20 ≤ mean (PairBias.bit (C q)) ∧
      mean (PairBias.bit (C q)) ≤ (19:ℚ)/20)
    (room : 330000 * Fintype.card Q < N/4) :
    let fit : 4*(N/4) ≤ N := Nat.mul_div_le N 4
    ∃ σ : Equiv.Perm (Fin N), ∃ m : Fin (N/4) → Choice, ∀ q,
      (N:ℚ)/500 < total fit (fun p => crossing (colors (C q) p)) σ m := by
  let k := N/4
  let fit : 4*k ≤ N := Nat.mul_div_le N 4
  have kp : 0 < k := by dsimp only [k];omega
  have kq : (0:ℚ) < k := by exact_mod_cast kp
  have rq : (0:ℚ) < k/100 := div_pos kq (by norm_num)
  have budget : (330000:ℚ)*Fintype.card Q < k := by exact_mod_cast room
  have small : (∑ _q : Q, 33*(k:ℚ)/((k:ℚ)/100)^2) < 1 := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    have form : (Fintype.card Q:ℚ)*(33*k/((k:ℚ)/100)^2) = 330000*Fintype.card Q/k := by
      field_simp;ring
    rw [form]
    exact (div_lt_one kq).mpr budget
  obtain ⟨σ,m,h⟩ := simultaneous (by omega : 8≤N) fit
    (fun q p => crossing (colors (C q) p)) (fun _ p => SourceFourChoices.bounded _)
    (fun _ => (k:ℚ)/100) (fun _ => rq) small
  refine ⟨σ,m,fun q => ?_⟩
  have mu := SourceFourMean.actual_lower large (C q) (balance q).1 (balance q).2
  have low := (abs_lt.mp (h q)).1
  have weighted := mul_le_mul_of_nonneg_left mu kq.le
  have nk : N ≤ 5*k := by dsimp only [k];omega
  have nkq : (N:ℚ) ≤ 5*k := by exact_mod_cast nk
  change -((k:ℚ)/100) < total fit (fun p => crossing (colors (C q) p)) σ m-
    k*mean (chance (C q)) at low
  linarith only [low,weighted,nkq]

#print axioms mean_total
#print axioms tail
#print axioms simultaneous
#print axioms full_blocks
end Paper7.SourceFourConcentration
