import FiberMatchTape
import Paper7.NativePhysicalSlotRanks

namespace Paper7.DiagonalFrontend.FiberMatchTape

variable {A : Type} (h : A→Nat) (wanted lower : A→Nat) (own : Inside h→Nat)

/-- The charged first-match does not merely return a matching bit: it
returns the smallest matching ordinal. If no real candidate matches,
the unique last sentinel returns. -/
theorem first_is_least (a : A) :
    let m := mask h wanted lower own a
    let x := FiberSuccessorTape.first (fun a=>h a+1)
      (mask h wanted lower own) (live h wanted lower own) a
    m x=true ∧ ∀ j : Fin (h a+1), m j=true → x.val≤j.val := by
  let m := mask h wanted lower own a
  let j₀ : Fin (NativePhysicalSlots.slots m).length := ⟨0,live h wanted lower own a⟩
  let x := NativePhysicalSlots.physical m j₀
  change m x=true ∧ ∀ j : Fin (h a+1), m j=true → x.val≤j.val
  refine ⟨NativePhysicalSlots.occupied m j₀,?_⟩
  intro j active
  by_cases ordered : x.val≤j.val
  · exact ordered
  · have smaller : j.val<x.val := by omega
    have guard : NativePhysicalSlots.extendFlags m j.val=true := by
      unfold NativePhysicalSlots.extendFlags
      rw [dif_pos j.isLt]
      exact active
    have bad := PermissionExposedCompactRank.ordered _ smaller guard
    have rank := NativePhysicalSlots.rank_ordinal m j₀
    change PermissionExposedCompactRank.rank (NativePhysicalSlots.extendFlags m) x.val=0 at rank
    rw [rank] at bad
    omega

#print axioms first_is_least
end Paper7.DiagonalFrontend.FiberMatchTape
