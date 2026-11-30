import Paper7.AlgebraPermissionAdaptiveQuads
import Paper7.AlgebraPermissionRepairVertices
import Paper7.AlgebraPermissionRepairSwitch

/-! Lift the two actually sampled unread owners of every retained
quadruple to the exact positions of the repaired six-vertex gadget. -/

namespace Paper7.PermissionRepairedPorts

open Finset DrawLaw TourSampling PermissionPureVertices PermissionRepairVertices
  PermissionSecretTour PermissionEligiblePins PermissionBundleFrame PermissionPhysicalSecret
  PermissionMarkedDraw PermissionRetainedQuads CopyCuts
open scoped Classical BigOperators

def which : Fin 4→End4 := ![Sum.inl false,Sum.inl true,Sum.inr false,Sum.inr true]
theorem which_inj : Function.Injective which := by decide

variable {N K k : ℕ} (fit:6*k≤N) (σ:Equiv.Perm (Fin N)) (marks:Fin k→PairRounding.Option (Fin K))
  (s:Frame (Edge N) K) (D:Finset (Fin N))

def four (i:Fin k) (j:Fin 4) := project (BlockSpread.actual fit i) σ (which j)

theorem four_inj : Function.Injective (fun t:Fin k×Fin 4=>four fit σ t.1 t.2) := by
  intro x y eq
  change σ (SixSwitch.index fit (x.1,BlockSpread.slot (which x.2))) =
    σ (SixSwitch.index fit (y.1,BlockSpread.slot (which y.2))) at eq
  have block := SixSwitch.index_inj fit (σ.injective eq)
  exact Prod.ext (congrArg (fun z:Fin k×Fin 6=>z.1) block)
    (which_inj (BlockSpread.slot_inj (congrArg (fun z:Fin k×Fin 6=>z.2) block)))

def S := eligible (physical N) s D
noncomputable def selected := retained SixPorts.physical (S s D) fit σ marks

def pin (i:Fin k) (b:Bool) : Port N K :=
  (SixPorts.endpoint fit σ (i,b),SixPorts.copyAt marks (i,b))

theorem allowed (i:selected fit σ marks s D) (b:Bool) :
    pin fit σ marks i.val b ∈ S s D := by
  have h := (mem_filter.mp i.property).2
  cases b
  · exact h.1
  · exact h.2

theorem pin_four (i:Fin k) (b:Bool) :
    (pin fit σ marks i b).1.val =
      (four fit σ i (if b then 2 else 0),four fit σ i (if b then 3 else 1)) := by
  cases b <;> rfl

theorem clean (i:selected fit σ marks s D) (j:Fin 4) : four fit σ i.val j∉D := by
  have far (b:Bool) := (mem_filter.mp (allowed fit σ marks s D i b)).2.2.2
  have endpoints (b:Bool) : four fit σ i.val (if b then 2 else 0)∉D ∧
      four fit σ i.val (if b then 3 else 1)∉D := by
    have missing := far b
    simp only [touching,mem_filter,mem_univ,true_and,not_or] at missing
    change (pin fit σ marks i.val b).1.val.1∉D ∧ (pin fit σ marks i.val b).1.val.2∉D at missing
    rwa [pin_four] at missing
  fin_cases j
  · exact (endpoints false).1
  · exact (endpoints false).2
  · exact (endpoints true).1
  · exact (endpoints true).2

def slot : Fin 6→Fin 4⊕Bool := ![.inl 0,.inl 1,.inr false,.inl 2,.inr true,.inl 3]
theorem slot_inj : Function.Injective slot := by decide

variable {I V:Type} (v:I→Fin 4→V) (f:I×Bool↪V)

def build (t:I×Fin 6) := (slot t.2).elim (v t.1) (fun b=>f (t.1,b))

theorem unique (vinj:Function.Injective (fun t:I×Fin 4=>v t.1 t.2)) (disj:∀i b j h,f (i,b)≠v j h) :
    Function.Injective (build v f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  cases ex : slot x with
  | inl a =>
    cases ey : slot y with
    | inl b =>
      have same : (i,a)=(j,b) := vinj (by simpa [build,ex,ey] using eq)
      exact Prod.ext (congrArg (fun z:I×Fin 4=>z.1) same) (slot_inj (by rw [ex,ey,show a=b from congrArg Prod.snd same]))
    | inr b => exact ((disj j b i a) (by simpa [build,ex,ey] using eq.symm)).elim
  | inr a =>
    cases ey : slot y with
    | inl b => exact ((disj i a j b) (by simpa [build,ex,ey] using eq)).elim
    | inr b =>
      have same : (i,a)=(j,b) := f.injective (by simpa [build,ex,ey] using eq)
      exact Prod.ext (congrArg (fun z:I×Bool=>z.1) same) (slot_inj (by rw [ex,ey,show a=b from congrArg Prod.snd same]))

#print axioms four_inj
#print axioms allowed
#print axioms pin_four
#print axioms clean
#print axioms unique

end Paper7.PermissionRepairedPorts
