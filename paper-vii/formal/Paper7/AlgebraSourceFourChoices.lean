import Paper7.AlgebraSourceFourSpread
import Paper7.AlgebraFixedSwitch

/-! The exact original pair of independent uniform path choices in a
four-vertex switch. The mixed-colour conditional crossing probability is
at least one third, including the cases where both witnessed colours lie
on one path. -/
namespace Paper7.SourceFourChoices
open Finset MainAverage DrawLaw TourSampling HCSwitch
open scoped Classical BigOperators

abbrev Choice := Fin 3 × Fin 3

def crossing (c : Bool × Fin 3 → Bool) (m : Choice) : ℚ :=
  if c (false,m.1) ≠ c (true,m.2) then 1 else 0

def Mixed (c : Bool × Fin 3 → Bool) : Prop := ∃ u v, c u ≠ c v

instance (c : Bool × Fin 3 → Bool) : Decidable (Mixed c) :=
  inferInstanceAs (Decidable (∃ u v, c u ≠ c v))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem mixed_min : ∀ c : Bool × Fin 3 → Bool,
    indicator (Mixed c) / 3 ≤ mean (crossing c) := by
  intro c
  cases a : c (false,0) <;> cases b : c (false,1) <;> cases d : c (false,2) <;>
    cases e : c (true,0) <;> cases f : c (true,1) <;> cases g : c (true,2) <;>
    norm_num [mean,crossing,Mixed,indicator,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Prod.exists,Bool.exists_bool,Fin.exists_fin_succ,a,b,d,e,f,g]

def inverseSlot (j : Fin 4) : End4 :=
  if j = 0 then Sum.inl false else if j = 1 then Sum.inl true
  else if j = 2 then Sum.inr false else Sum.inr true

theorem inverseSlot_injective : Function.Injective inverseSlot := by decide

theorem inverseSlot_slot : ∀ x, inverseSlot (SourceFourSpread.slot x) = x := by decide

def seat {N : ℕ} (p : End4 ↪ Fin N) : Fin 4 ↪ Fin N :=
  (⟨inverseSlot,inverseSlot_injective⟩ : Fin 4 ↪ End4).trans p

def step (h : Bool × Fin 3) : Bool ↪ Fin 4 where
  toFun b := if b then (localArc h).2 else (localArc h).1
  inj' := by
    have distinct : ∀ h : Bool × Fin 3, (localArc h).1 ≠ (localArc h).2 := by decide
    intro a b eq
    cases a <;> cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at eq ⊢
    · exact False.elim (distinct h eq)
    · exact False.elim (distinct h eq.symm)

def colors {N : ℕ} (C : Arrow (Fin N) → Bool) (p : End4 ↪ Fin N)
    (h : Bool × Fin 3) : Bool := C ((step h).trans (seat p))

theorem first_arc {N : ℕ} (p : End4 ↪ Fin N) :
    (step (false,0)).trans (seat p) = (split p).1 := by
  ext b
  cases b <;> rfl

theorem last_arc {N : ℕ} (p : End4 ↪ Fin N) :
    (step (false,2)).trans (seat p) = (split p).2 := by
  ext b
  cases b <;> rfl

theorem mixed_of_opposite {N : ℕ} (C : Arrow (Fin N) → Bool) (p : End4 ↪ Fin N)
    (h : C (split p).1 ≠ C (split p).2) : Mixed (colors C p) := by
  refine ⟨(false,0),(false,2),?_⟩
  simpa only [colors,first_arc,last_arc] using h

theorem bounded (c : Bool × Fin 3 → Bool) (m : Choice) : |crossing c m| ≤ 1 := by
  unfold crossing; split <;> norm_num

theorem nonnegative (c : Bool × Fin 3 → Bool) (m : Choice) : 0 ≤ crossing c m := by
  unfold crossing; split <;> norm_num

noncomputable def chance {N : ℕ} (C : Arrow (Fin N) → Bool) (p : End4 ↪ Fin N) : ℚ :=
  mean (crossing (colors C p))

theorem opposite_min {N : ℕ} (C : Arrow (Fin N) → Bool) (p : End4 ↪ Fin N) :
    indicator (C (split p).1 ≠ C (split p).2) / 3 ≤ chance C p := by
  apply le_trans _ (mixed_min (colors C p))
  unfold indicator
  by_cases h : C (split p).1 ≠ C (split p).2
  · rw [if_pos h,if_pos (mixed_of_opposite C p h)]
  · rw [if_neg h]; split <;> norm_num

#print axioms mixed_min
#print axioms mixed_of_opposite
#print axioms opposite_min
end Paper7.SourceFourChoices
