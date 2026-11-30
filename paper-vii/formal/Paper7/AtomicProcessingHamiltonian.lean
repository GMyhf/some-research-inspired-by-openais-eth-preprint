import Paper7.AtomicProcessingPair
import Paper7.AlgebraSourceFourRestriction

/-! Return to the legal physical source selected by the simultaneous-cut
theorem. The two retained bit coordinates are the actual two live signs, and
the scalar on the very same source detects whether its ordinary count is nonzero. -/
namespace Paper7.AtomicProcessing
open Finset MainAverage DrawLaw TourSampling HCSwitch HCPermissions OrdinaryPermissions
open SourceFourChoices SourceFourConcentration SourceFourOriginal CopyCuts AnalysisSplit
open FinitePrecision
open scoped Classical BigOperators
variable {N K : ℕ} {Q : Type} [Fintype Q]

theorem nonzero_count {k : ℕ} (X Y : Finset (Fin k)) :
    (∏i : Fin k, ((sourceBits X i).toNat+(sourceBits Y i).toNat))≠0 ↔ absent X Y=0 := by
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h
    apply Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr _)
    intro i hi
    have missing : i∉X ∧ i∉Y := by simpa using hi
    exact h i (mem_univ i) (by simp [sourceBits,missing.1,missing.2])
  · intro h i _
    by_contra! hzero
    have hh : i∉X ∧ i∉Y := by
      by_cases hx : i∈X <;> by_cases hy : i∈Y <;> simp_all [sourceBits]
    have hi : i∈(X∪Y)ᶜ := by simpa using hh
    exact (Finset.card_pos.mpr ⟨i,hi⟩).ne' h

theorem same_source [Nonempty (Fin K)] (root : Fin N) (large : 320≤N)
    (c : Q→Port N K→Bool)
    (lo : ∀q, (Fintype.card (CopyCuts.Edge N):ℚ)*K/10≤
      SourceSampling.population (fun q e j => c q (e,j)) q)
    (hi : ∀q, SourceSampling.population (fun q e j => c q (e,j)) q≤9*Fintype.card (CopyCuts.Edge N)*K/10)
    (copyRoom : 100*Fintype.card Q≤N*(N-1)) (room : 330000*Fintype.card Q<N/4) :
    let fit : 4*(N/4)≤N := Nat.mul_div_le N 4
    ∃ (rep : CopyCuts.Edge N→Fin K) (σ : Equiv.Perm (Fin N)) (chosen : Fin (N/4)→Bool→Fin 3),
      (∀ X Y : Finset (Fin (N/4)),
        let modelCount := countCNF root (expand rep (fun e =>
          decide (enabled (ring fit σ) chosen (pairSigns X Y) e.1 e.2)))
        modelCount=(∏i,((sourceBits X i).toNat+(sourceBits Y i).toNat)) ∧
        (modelCount≠0 ↔ absent X Y=0) ∧
        (∑i : Fin (N/4), (1-((sourceBits X i).toNat:ℤ))*(1-((sourceBits Y i).toNat:ℤ))) =
          (absent X Y:ℤ)) ∧
      ∀q,(N:ℚ)/500<crossings (ArcFactors.owner (ring fit σ) chosen (color (fun q e j => c q (e,j)) rep) false)
        (ArcFactors.owner (ring fit σ) chosen (color (fun q e j => c q (e,j)) rep) true) q := by
  obtain ⟨rep,σ,chosen,count,cuts⟩ := SourceFourRestriction.copies root large c lo hi copyRoom room
  refine ⟨rep,σ,chosen,?_,cuts⟩
  intro X Y
  dsimp only
  rw [count]
  exact ⟨retained_count _ _,nonzero_count _ _,scalar_sum _ _⟩

end Paper7.AtomicProcessing
