import Paper7.AlgebraPermissionMarkedCube
import Paper7.AlgebraPermissionRepairSwitch

/-! Only the two marked arc owners of each repaired switch vary. A
prescribed copy completes its arc's actual conjunction and every other
physical bit stays constant across the subcube. -/

namespace Paper7.PermissionRepairedInputs

open Finset PermissionRepairSwitch PermissionBundleFrame PermissionMarkedCube
open scoped Classical BigOperators

variable {B V : Type} [Fintype B] [DecidableEq V] (T : SixSwitch.Blocks B V)

theorem live (signal : B→Bool→Bool) (i:B) (b:Bool) :
    enabled T signal (SixSwitch.v T i (tail b).castSucc) (SixSwitch.v T i (head b)) ↔ signal i b=true := by
  have e := (chosen T (fun _:B=>b) i b).mpr rfl
  constructor
  · intro h;exact h.2 i b rfl rfl
  · intro bit
    refine ⟨e ▸ permitted T (fun _:B=>b) _,?_⟩
    intro j c same _
    have indices := T.port.injective same
    have equalB := congrArg (fun t:B×Fin 6=>t.1) indices
    have equalSlot := congrArg (fun t:B×Fin 6=>t.2) indices
    have equalBool := (by decide:Function.Injective (fun z : Bool=>(tail z).castSucc)) equalSlot
    have bi : i=j := equalB
    have bc : b=c := equalBool
    subst j;subst c;exact bit

omit [Fintype B] [DecidableEq V] in
theorem frozen (signal : B→Bool→Bool) (u w:V)
    (outside : ∀ i b, (u,w)≠(SixSwitch.v T i (tail b).castSucc,SixSwitch.v T i (head b))) :
    enabled T signal u w ↔ edge T u w := by
  exact ⟨And.left,fun ok=>⟨ok,fun i b h j=>(outside i b (Prod.ext h j)).elim⟩⟩

variable {I E : Type} [Fintype E] [DecidableEq E] {K : ℕ} [Nonempty (Fin K)]
  (s:Frame E K) (a:I↪E) (owner:I→Fin K)

theorem elsewhere (x y:E→Bool) (unchanged : ∀ e, (∀i,a i≠e) → x e=y e)
    (p:E×Fin K) (outside : ∀i,(a i,owner i)≠p) :
    fill s (rep s a owner) x p=fill s (rep s a owner) y p := by
  rcases p with ⟨e,j⟩
  by_cases mark : ∃i,a i=e
  · obtain ⟨i,rfl⟩ := mark
    have ne : j≠owner i := fun eq=>outside i (Prod.ext rfl eq.symm)
    simp [fill,sampled,ne]
  · have eq := unchanged e (fun i h=>mark ⟨i,h⟩)
    simp [fill,eq]

#print axioms live
#print axioms frozen
#print axioms elsewhere
end Paper7.PermissionRepairedInputs
