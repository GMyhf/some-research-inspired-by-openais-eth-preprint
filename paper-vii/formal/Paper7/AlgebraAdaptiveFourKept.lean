import Paper7.AlgebraAdaptiveFourSelection

/-! The same actual sampled four-blocks after deleting every block
touching a forbidden internal path arc. -/
namespace Paper7.AdaptiveFour
open Finset MainAverage DrawLaw TourSampling SourceFourChoices SourceFourMoments SourceFourConcentration
open scoped Classical BigOperators
variable {N k : ℕ} {Q : Type} [Fintype Q]

noncomputable def kept (fit : 4*k≤N) (B : Finset (Arrow (Fin N))) (σ : Equiv.Perm (Fin N)) : Finset (Fin k) :=
  univ.filter (fun i=>¬∃ h : Bool×Fin 3,
    (step h).trans (seat (project (SourceFourSpread.actual fit i) σ))∈B)

noncomputable def retainedCross (fit : 4*k≤N) (B : Finset (Arrow (Fin N))) (C : Arrow (Fin N) → Bool)
    (σ : Equiv.Perm (Fin N)) (m : Fin k → Choice) : ℚ :=
  ∑ i∈kept fit B σ,
    crossing (colors C (project (SourceFourSpread.actual fit i) σ)) (m i)

theorem kept_safe (fit : 4*k≤N) (B : Finset (Arrow (Fin N))) (σ : Equiv.Perm (Fin N))
    (i : Fin k) (inside : i∈kept fit B σ) (h : Bool×Fin 3) :
    (step h).trans (seat (project (SourceFourSpread.actual fit i) σ))∉B :=
  fun bad=>(mem_filter.mp inside).2 ⟨h,bad⟩

theorem lost_cross (fit : 4*k≤N) (B : Finset (Arrow (Fin N))) (C : Arrow (Fin N) → Bool)
    (σ : Equiv.Perm (Fin N)) (m : Fin k → Choice) :
    total fit (fun p=>crossing (colors C p)) σ m ≤
      retainedCross fit B C σ m+rejectedTotal fit B σ m := by
  unfold retainedCross kept rejectedTotal total
  rw [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  dsimp only [observation]
  unfold rejected indicator
  by_cases hit : ∃ h : Bool×Fin 3,
      (step h).trans (seat (project (SourceFourSpread.actual fit i) σ))∈B
  · simp only [hit,not_true_eq_false,if_false,if_true,zero_add]
    exact (abs_le.mp (SourceFourChoices.bounded _ _)).2
  · simp only [hit,not_false_eq_true,if_true,if_false,add_zero,le_refl]

theorem cardinal_identity (fit : 4*k≤N) (B : Finset (Arrow (Fin N)))
    (σ : Equiv.Perm (Fin N)) (m : Fin k → Choice) :
    ((kept fit B σ).card:ℚ)+rejectedTotal fit B σ m=k := by
  have counted : ((kept fit B σ).card:ℚ) = ∑ i : Fin k,
      indicator (¬∃ h : Bool×Fin 3,
        (step h).trans (seat (project (SourceFourSpread.actual fit i) σ))∈B) := by
    simp [kept,indicator]
  rw [counted]
  unfold rejectedTotal total
  rw [←sum_add_distrib]
  have each (i : Fin k) :
      indicator (¬∃ h : Bool×Fin 3,
        (step h).trans (seat (project (SourceFourSpread.actual fit i) σ))∈B) +
      observation fit (fun p (_:Choice)=>rejected B p) i σ m = 1 := by
    dsimp only [observation]
    unfold rejected indicator
    split <;> simp_all
  simp only [each,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem original (large : 1000≤N) (positive : 0<k) (fit : 4*k≤N)
    (C : Q → Arrow (Fin N) → Bool)
    (balance : ∀ q, (2:ℚ)/25≤mean (PairBias.bit (C q)) ∧ mean (PairBias.bit (C q))≤(23:ℚ)/25)
    (B : Finset (Arrow (Fin N)))
    (room : (82500:ℚ)*Fintype.card Q/k+1200*B.card/(N*(N-1))<1) :
    ∃ σ : Equiv.Perm (Fin N), ∃ m : Fin k → Choice,
      (199:ℚ)*k/200 < (kept fit B σ).card ∧
      (∀ q, (3:ℚ)*k/200 < retainedCross fit B (C q) σ m) ∧
      ∀ i∈kept fit B σ, ∀ h : Bool×Fin 3,
        (step h).trans (seat (project (SourceFourSpread.actual fit i) σ))∉B := by
  obtain ⟨σ,m,crosses,rejects⟩ := sampled large positive fit C balance B room
  have count := cardinal_identity fit B σ m
  refine ⟨σ,m,by linarith only [count,rejects],fun q=>?_,kept_safe fit B σ⟩
  have loss := lost_cross fit B (C q) σ m
  have more := crosses q
  linarith only [loss,more,rejects]

#print axioms kept_safe
#print axioms lost_cross
#print axioms cardinal_identity
#print axioms original
end Paper7.AdaptiveFour
