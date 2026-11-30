import Paper7.AlgebraSourceFourOriginal

/-! Original full-block restriction, without discarding any random block.
Every sign remains one actual permission clause of the same rigid CNF. -/
namespace Paper7.SourceFourRestriction
open Finset MainAverage DrawLaw TourSampling HCSwitch HCPermissions OrdinaryPermissions
open SourceFourChoices SourceFourConcentration SourceFourOriginal CopyCuts AnalysisSplit
open scoped Classical BigOperators

variable {N K : ℕ} {Q : Type} [Fintype Q]

theorem original (root : Fin N) (large : 320 ≤ N) (rep : CopyCuts.Edge N → Fin K)
    (C : Q → Fin N × Fin N → Bool)
    (balance : ∀ q h, N*(N-1) ≤ 20*(MixedDraw.colors (C q) h).card)
    (room : 330000*Fintype.card Q < N/4) :
    let fit : 4*(N/4) ≤ N := Nat.mul_div_le N 4
    ∃ (σ : Equiv.Perm (Fin N)) (chosen : Fin (N/4) → Bool → Fin 3),
      (∀ s : Fin (N/4) → Bool → Bool,
        Fintype.card (model (immutable (loopless N) root (bits (fun _ => true)
          (fun e j => if j=rep e then decide (enabled (ring fit σ) chosen s e.val.1 e.val.2) else true)))) =
          ∏ i, ((s i false).toNat+(s i true).toNat)) ∧
      ∀ q, (N:ℚ)/500 < crossings (ArcFactors.owner (ring fit σ) chosen C false)
        (ArcFactors.owner (ring fit σ) chosen C true) q := by
  let fit : 4*(N/4) ≤ N := Nat.mul_div_le N 4
  obtain ⟨σ,m,h⟩ := full_blocks large (arcColor C)
    (fun q => balanced_mean (by omega) (C q) (balance q)) room
  refine ⟨σ,pick m,fun s => fixed_restriction rep root (by omega) fit σ (pick m) s,?_⟩
  intro q
  exact (h q).trans_eq (total_crossings fit σ C m q)

theorem copies [Nonempty (Fin K)] (root : Fin N) (large : 320 ≤ N)
    (c : Q → Port N K → Bool)
    (lo : ∀ q, (Fintype.card (CopyCuts.Edge N):ℚ)*K/10 ≤
      SourceSampling.population (fun q e j => c q (e,j)) q)
    (hi : ∀ q, SourceSampling.population (fun q e j => c q (e,j)) q ≤
      9*Fintype.card (CopyCuts.Edge N)*K/10)
    (copyRoom : 100*Fintype.card Q ≤ N*(N-1))
    (room : 330000*Fintype.card Q < N/4) :
    let fit : 4*(N/4) ≤ N := Nat.mul_div_le N 4
    ∃ (rep : CopyCuts.Edge N → Fin K) (σ : Equiv.Perm (Fin N))
        (chosen : Fin (N/4) → Bool → Fin 3),
      (∀ s : Fin (N/4) → Bool → Bool,
        countCNF root (expand rep (fun e => decide (enabled (ring fit σ) chosen s e.1 e.2))) =
          ∏ i, ((s i false).toNat+(s i true).toNat)) ∧
      ∀ q, (N:ℚ)/500 <
        crossings (ArcFactors.owner (ring fit σ) chosen (color (fun q e j => c q (e,j)) rep) false)
          (ArcFactors.owner (ring fit σ) chosen (color (fun q e j => c q (e,j)) rep) true) q := by
  obtain ⟨rep,balance⟩ := CopyCuts.balanced (fun q e j => c q (e,j)) lo hi copyRoom
  obtain ⟨σ,chosen,actual,cuts⟩ := original root large rep
    (color (fun q e j => c q (e,j)) rep) balance room
  exact ⟨rep,σ,chosen,actual,cuts⟩

#print axioms original
#print axioms copies
end Paper7.SourceFourRestriction
