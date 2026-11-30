import Paper7.AlgebraSourceFourConcentration

/-! The original adaptive proof's 0.08 balanced arc law has strictly
more than 0.04 crossing probability at the actual four-tuple law. -/
namespace Paper7.AdaptiveFour
open Finset MainAverage DrawLaw TourSampling SourceFourChoices SourceFourMoments SourceFourMean
open scoped Classical BigOperators

theorem crossing_mean {N : ℕ} (large : 1000≤N) (C : Arrow (Fin N) → Bool)
    (red : (2:ℚ)/25≤mean (PairBias.bit C))
    (blue : mean (PairBias.bit C)≤(23:ℚ)/25) :
    (1:ℚ)/25 < mean (chance C) := by
  letI : Nonempty (Arrow (Fin N)) := Fintype.card_pos_iff.mp (by
    simp only [Fintype.card_embedding_eq,Fintype.card_bool,Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr (by omega))
  letI : Nonempty (End4 ↪ Fin N) := Fintype.card_pos_iff.mp (by
    simp only [Fintype.card_embedding_eq,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr (by omega))
  have base : (92:ℚ)/625≤mean (opposite C) := by
    rw [independent]
    have h := mul_nonneg (sub_nonneg.mpr red) (sub_nonneg.mpr blue)
    nlinarith only [h]
  have drift := (abs_le.mp (DrawLaw.two (by omega : 8≤N) (opposite C) (bounded C))).1
  have mixed := mean_mono (opposite_min C)
  rw [mean_div] at mixed
  have pos : (0:ℚ)<N := by exact_mod_cast (show 0<N by omega)
  have big : (1000:ℚ)≤N := by exact_mod_cast large
  have error : (8:ℚ)/N≤1/125 := (div_le_iff₀ pos).mpr (by linarith only [big])
  change mean (fun p : End4 ↪ Fin N => opposite C (split p))/3≤mean (chance C) at mixed
  linarith only [base,drift,mixed,error]

theorem subtuple_uniform {N : ℕ} (large : 4≤N) (a : Bool ↪ End4)
    (f : Arrow (Fin N) → ℚ) : mean (fun p : End4 ↪ Fin N => f (a.trans p))=mean f := by
  letI : Nonempty (End4 ↪ Fin N) := Fintype.card_pos_iff.mp (by
    simp only [Fintype.card_embedding_eq,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr large)
  let q : End4 ↪ Fin N := Classical.arbitrary _
  rw [←TourSampling.uniform q (fun p=>f (a.trans p))]
  exact TourSampling.uniform (a.trans q) f

theorem path_arc_uniform {N : ℕ} (large : 4≤N) (h : Bool×Fin 3)
    (f : Arrow (Fin N) → ℚ) :
    mean (fun p : End4 ↪ Fin N => f ((step h).trans (seat p)))=mean f :=
  subtuple_uniform large ((step h).trans ⟨inverseSlot,inverseSlot_injective⟩) f

def rejected {N : ℕ} (B : Finset (Arrow (Fin N))) (p : End4 ↪ Fin N) : ℚ :=
  indicator (∃ h : Bool×Fin 3, (step h).trans (seat p)∈B)

theorem rejection_union {N : ℕ} (B : Finset (Arrow (Fin N))) (p : End4 ↪ Fin N) :
    rejected B p ≤ ∑ h : Bool×Fin 3, indicator ((step h).trans (seat p)∈B) := by
  by_cases hit : ∃ h : Bool×Fin 3, (step h).trans (seat p)∈B
  · obtain ⟨h,hh⟩ := hit
    have one : indicator ((step h).trans (seat p)∈B)=1 := if_pos hh
    have total := single_le_sum (s:=univ) (f:=fun h : Bool×Fin 3=>indicator ((step h).trans (seat p)∈B))
      (fun _ _=>by dsimp only;unfold indicator;split <;> norm_num) (mem_univ h)
    dsimp only at total
    rw [one] at total
    have yes : ∃ j : Bool×Fin 3, (step j).trans (seat p)∈B := ⟨h,hh⟩
    simpa only [rejected,indicator,if_pos yes] using total
  · rw [rejected,show indicator (∃ h : Bool×Fin 3, (step h).trans (seat p)∈B)=0 from if_neg hit]
    exact sum_nonneg (fun _ _=>by unfold indicator;split <;> norm_num)

theorem rejection_mean {N : ℕ} (large : 4≤N) (B : Finset (Arrow (Fin N))) :
    mean (rejected B) ≤ 6*B.card/(N*(N-1)) := by
  have h := mean_mono (rejection_union B)
  rw [MainAverage.mean_sum] at h
  have each (j : Bool×Fin 3) :
      mean (fun p : End4 ↪ Fin N => indicator ((step j).trans (seat p)∈B)) =
        mean (fun e : Arrow (Fin N)=>indicator (e∈B)) :=
    path_arc_uniform large j (fun e=>indicator (e∈B))
  simp only [each] at h
  have mass : mean (fun e : Arrow (Fin N)=>indicator (e∈B))=(B.card:ℚ)/Fintype.card (Arrow (Fin N)) := by
    unfold mean indicator
    simp
  rw [mass] at h
  have count : Fintype.card (Arrow (Fin N))=N*(N-1) := by
    simp only [Fintype.card_embedding_eq,Fintype.card_bool,Fintype.card_fin,
      Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one]
    ring
  simpa only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,count,Nat.cast_mul,show (2:ℕ)*3=6 by decide,Nat.cast_ofNat,
    Nat.cast_sub (by omega : 1≤N),Nat.cast_one,mul_div_assoc] using h

#print axioms crossing_mean
#print axioms path_arc_uniform
#print axioms rejection_mean
end Paper7.AdaptiveFour
