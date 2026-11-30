import Paper7.AlgebraAdaptiveFourTail

/-! The original simultaneous four-block crossing and forbidden-block
rejection estimates, with the source's 0.02 and 0.005 thresholds. -/
namespace Paper7.AdaptiveFour
open Finset MainAverage DrawLaw TourSampling SourceFourChoices SourceFourMoments SourceFourConcentration
open scoped Classical BigOperators
variable {N k : ℕ} {Q : Type} [Fintype Q]

theorem sampled (large : 1000≤N) (positive : 0<k) (fit : 4*k≤N)
    (C : Q → Arrow (Fin N) → Bool)
    (balance : ∀ q, (2:ℚ)/25≤mean (PairBias.bit (C q)) ∧ mean (PairBias.bit (C q))≤(23:ℚ)/25)
    (B : Finset (Arrow (Fin N)))
    (room : (82500:ℚ)*Fintype.card Q/k+1200*B.card/(N*(N-1))<1) :
    ∃ σ : Equiv.Perm (Fin N), ∃ m : Fin k → Choice,
      (∀ q, (k:ℚ)/50 < total fit (fun p=>crossing (colors (C q) p)) σ m) ∧
      rejectedTotal fit B σ m < (k:ℚ)/200 := by
  have kp : (0:ℚ)<k := by exact_mod_cast positive
  have kn : (k:ℚ)≠0 := kp.ne'
  have noise : (∑ _q : Q,33*(k:ℚ)/((k:ℚ)/50)^2)=(82500:ℚ)*Fintype.card Q/k := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    field_simp
    ring
  have rejected : law (rejectedTotal fit B)/((k:ℚ)/200)≤1200*B.card/(N*(N-1)) := by
    rw [rejected_average]
    have cancel : ((k:ℚ)*mean (rejected B))/((k:ℚ)/200)=200*mean (rejected B) := by
      field_simp
    rw [cancel]
    calc
      _≤(200:ℚ)*(6*B.card/((N:ℚ)*(N-1))) := mul_le_mul_of_nonneg_left (rejection_mean (by omega) B) (by norm_num)
      _=_ := by ring
  have budget : (∑ _q : Q,33*(k:ℚ)/((k:ℚ)/50)^2)+law (rejectedTotal fit B)/((k:ℚ)/200)<1 := by
    rw [noise]
    exact (add_le_add_left rejected _).trans_lt room
  obtain ⟨σ,m,h,rej⟩ := joint (by omega : 8≤N) fit
    (fun q p=>crossing (colors (C q) p)) (fun _ p=>SourceFourChoices.bounded _)
    (fun _=>(k:ℚ)/50) (fun _=>div_pos kp (by norm_num))
    (rejectedTotal fit B) (rejected_nonnegative fit B) ((k:ℚ)/200)
    (div_pos kp (by norm_num)) budget
  refine ⟨σ,m,fun q=>?_,rej⟩
  have mu := crossing_mean large (C q) (balance q).1 (balance q).2
  have weighted := mul_lt_mul_of_pos_left mu kp
  have lower := (abs_lt.mp (h q)).1
  change -((k:ℚ)/50) < total fit (fun p=>crossing (colors (C q) p)) σ m-k*mean (chance (C q)) at lower
  linarith only [weighted,lower]

#print axioms sampled
end Paper7.AdaptiveFour
