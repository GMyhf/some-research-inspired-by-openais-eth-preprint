import NonlinearProgram
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace NonlinearProgram

variable {J X Y R S : Type*} [CommRing R] [CommRing S]

def Gate.mapCoefficients {n : ℕ} (φ : R →+* S) : Gate J Y R n → Gate J Y S n
  | .source j => .source j
  | .ambient a => .ambient (fun y => φ (a y))
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .neg i => .neg i

def Program.mapCoefficients (φ : R →+* S) :
    {n : ℕ} → Program J Y R n → Program J Y S n
  | _, .empty => .empty
  | _, .push prev g => .push (prev.mapCoefficients φ) (g.mapCoefficients φ)

theorem Gate.baseChange {n : ℕ} (φ : R →+* S) (g : Gate J Y R n)
    (old : Fin n → X → Y → R) (message : J → X → R) (x : X) (y : Y) :
    (g.mapCoefficients φ).value (fun i x y => φ (old i x y))
        (fun j x => φ (message j x)) x y =
      φ (g.value old message x y) := by
  cases g <;> simp [Gate.mapCoefficients, Gate.value]

/-- Actual shared-register semantics commute with a ring homomorphism.
The new program has exactly the same dependent register count n. -/
theorem Program.baseChange {n : ℕ} (φ : R →+* S) (p : Program J Y R n)
    (message : J → X → R) (i : Fin n) (x : X) (y : Y) :
    (p.mapCoefficients φ).values (fun j x => φ (message j x)) i x y =
      φ (p.values message i x y) := by
  induction p generalizing x y with
  | empty => exact Fin.elim0 i
  | push prev g ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Program.mapCoefficients, Program.values, Fin.cases_zero]
      have h : (prev.mapCoefficients φ).values (fun j x => φ (message j x)) =
          (fun j x y => φ (prev.values message j x y)) := by
        funext j x' y'
        exact ih j x' y'
      rw [h]
      exact g.baseChange φ (prev.values message) message x y
    · exact ih j x y

end NonlinearProgram

namespace NativeGeometry

/-- Already at one bit, a unital ring lift to the next precision is impossible.
This is an obstruction to applying base change to a canonical representative. -/
theorem no_unital_ring_lift_two_to_four (φ : ZMod 2 →+* ZMod 4) : False := by
  have hz : (1 : ZMod 2) + 1 = 0 := by decide
  have h := congrArg φ hz
  simp only [map_add, map_one, map_zero] at h
  exact (by decide : (1 : ZMod 4) + 1 ≠ 0) h

end NativeGeometry

#print axioms NonlinearProgram.Gate.baseChange
#print axioms NonlinearProgram.Program.baseChange
#print axioms NativeGeometry.no_unital_ring_lift_two_to_four
