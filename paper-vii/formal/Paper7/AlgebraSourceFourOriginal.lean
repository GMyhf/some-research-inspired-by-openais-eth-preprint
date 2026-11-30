import Paper7.AlgebraSourceFourConcentration
import Paper7.AlgebraSourcePrice

/-! Connect the full original random four-switch sample to the original
physical permission CNF, retaining exactly floor(N/4) disjoint blocks and
one independently chosen original permission on each path. -/
namespace Paper7.SourceFourOriginal
open Finset MainAverage DrawLaw TourSampling SourceFourChoices SourceFourMoments
open SourceFourConcentration HCSwitch CopyCuts AnalysisSplit
open scoped Classical BigOperators

variable {N k K : ℕ} {Q : Type} [Fintype Q]

def pick (m : Fin k → Choice) (i : Fin k) (h : Bool) : Fin 3 :=
  if h then (m i).2 else (m i).1

theorem slot_inverse : ∀ j : Fin 4, SourceFourSpread.slot (inverseSlot j) = j := by decide

theorem seat_actual (fit : 4*k ≤ N) (σ : Equiv.Perm (Fin N)) (i : Fin k) (j : Fin 4) :
    seat (project (SourceFourSpread.actual fit i) σ) j = (ring fit σ).port (i,j) := by
  change σ (HCSwitch.index fit (i,SourceFourSpread.slot (inverseSlot j))) = _
  rw [slot_inverse]; rfl

theorem arc_actual (fit : 4*k ≤ N) (σ : Equiv.Perm (Fin N)) (i : Fin k) (h : Bool × Fin 3) :
    ((CopyCuts.arrows N).symm ((step h).trans (seat (project (SourceFourSpread.actual fit i) σ)))).val =
      directed (ring fit σ) i h := by
  apply Prod.ext <;> apply seat_actual

def arcColor (C : Q → Fin N × Fin N → Bool) (q : Q) (a : Arrow (Fin N)) : Bool :=
  C q (a false,a true)

omit [Fintype Q] in
theorem color_actual (fit : 4*k ≤ N) (σ : Equiv.Perm (Fin N)) (C : Q → Fin N × Fin N → Bool)
    (i : Fin k) (h : Bool × Fin 3) :
    colors (arcColor C q) (project (SourceFourSpread.actual fit i) σ) h =
      C q (directed (ring fit σ) i h) := by
  unfold colors arcColor
  exact congrArg (C q) (arc_actual fit σ i h)

omit [Fintype Q] in
theorem total_crossings (fit : 4*k ≤ N) (σ : Equiv.Perm (Fin N))
    (C : Q → Fin N × Fin N → Bool) (m : Fin k → Choice) (q : Q) :
    total fit (fun p => crossing (colors (arcColor C q) p)) σ m =
      crossings (ArcFactors.owner (ring fit σ) (pick m) C false)
        (ArcFactors.owner (ring fit σ) (pick m) C true) q := by
  unfold crossings
  rw [←sum_indicator_card]
  apply sum_congr rfl
  intro i _
  change (if colors (arcColor C q) (project (SourceFourSpread.actual fit i) σ) (false,(m i).1) ≠
    colors (arcColor C q) (project (SourceFourSpread.actual fit i) σ) (true,(m i).2) then (1:ℚ) else 0) = _
  simp only [color_actual,indicator,ArcFactors.owner,pick,Bool.false_eq_true,if_false,if_true]

theorem balanced_mean (large : 2 ≤ N) (C : Fin N × Fin N → Bool)
    (balance : ∀ h, N*(N-1) ≤ 20*(MixedDraw.colors C h).card) :
    (1:ℚ)/20 ≤ mean (PairBias.bit (fun a : Arrow (Fin N) => C (a false,a true))) ∧
      mean (PairBias.bit (fun a : Arrow (Fin N) => C (a false,a true))) ≤ (19:ℚ)/20 := by
  let D := Fintype.card (Arrow (Fin N))
  have card : D = N*(N-1) := (Fintype.card_congr (CopyCuts.arrows N)).symm.trans CopyCuts.edge_card
  have dp : (0:ℚ) < D := by
    rw [card]; exact_mod_cast Nat.mul_pos (by omega : 0<N) (by omega : 0<N-1)
  let eqv (h : Bool) : (MixedDraw.colors C h) ≃ {a : Arrow (Fin N) // C (a false,a true)=h} := {
    toFun := fun e => ⟨CopyCuts.arrows N ⟨e.val,decide_eq_true (mem_filter.mp e.property).2.1⟩,
      (mem_filter.mp e.property).2.2⟩
    invFun := fun a => ⟨(a.val false,a.val true),mem_filter.mpr ⟨mem_univ _,
      fun h => Bool.noConfusion (a.val.injective h),a.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun a => by apply Subtype.ext;ext b;cases b <;> rfl }
  have counts (h : Bool) : (MixedDraw.colors C h).card =
      Fintype.card {a : Arrow (Fin N) // C (a false,a true)=h} := by
    rw [←Fintype.card_coe]; exact Fintype.card_congr (eqv h)
  have all : (MixedDraw.colors C false).card+(MixedDraw.colors C true).card = D := by
    rw [counts,counts]
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun a : Arrow (Fin N) => C (a false,a true)))
    simpa only [Fintype.card_sigma,Fintype.sum_bool,add_comm] using h
  have numerator : (∑ a : Arrow (Fin N), PairBias.bit (fun a => C (a false,a true)) a) =
      (MixedDraw.colors C true).card := by
    rw [counts,←sum_indicator_card]
    apply sum_congr rfl
    intro a _
    cases h : C (a false,a true) <;> simp [PairBias.bit,indicator,h]
  have lo : (D:ℚ) ≤ 20*(MixedDraw.colors C true).card := by
    exact_mod_cast card ▸ balance true
  have hi : (20:ℚ)*(MixedDraw.colors C true).card ≤ 19*D := by
    have b := balance false
    rw [←card] at b
    have nat : 20*(MixedDraw.colors C true).card ≤ 19*D := by omega
    exact_mod_cast nat
  unfold mean
  rw [numerator]
  change 1/20 ≤ (MixedDraw.colors C true).card/(D:ℚ) ∧
    (MixedDraw.colors C true).card/(D:ℚ) ≤ 19/20
  constructor
  · apply (le_div_iff₀ dp).mpr;linarith only [lo]
  · apply (div_le_iff₀ dp).mpr;linarith only [hi]

#print axioms arc_actual
#print axioms total_crossings
#print axioms balanced_mean
end Paper7.SourceFourOriginal
