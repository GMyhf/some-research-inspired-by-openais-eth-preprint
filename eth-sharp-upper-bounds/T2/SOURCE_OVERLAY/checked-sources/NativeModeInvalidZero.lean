import NativeModeFoundation
import NativeModeBlockDenotation

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsActive PermissionCoordinateInput
open Menu (Wires Slot)
open NativeModeJetResponse (leftValue)
open scoped BigOperators

theorem left_slot_for (m : Mode) (q : Slot m.a) :
    ∃ i : Fin (m.more false q.1+1), m.slot false q.1 i=q := by
  have member : q ∈ m.groupList false q.1 := by
    unfold Mode.groupList groupIndices
    exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,
      by simp [endpoint]⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp member
  let i := Fin.cast (m.more_fit false q.1).symm j
  refine ⟨i,?_⟩
  unfold Mode.slot
  rw [show Fin.cast (m.more_fit false q.1) i=j from Fin.ext rfl]
  exact hj

theorem mode_invalid_left (m : Mode) (x : Wires m.a m.d→Bool) (q : Slot m.a)
    (bad : m.decoded x q=none) :
    (m.group false q.1 x).result=[false] := by
  obtain ⟨i,hi⟩ := left_slot_for m q
  apply (NativeBlockGroup.invalid_iff _).mpr
  refine ⟨i,?_⟩
  unfold NativeBlockGroup.good
  have z (r : Slot m.a) (hh : r=q) : m.decoded x r=none := by
    subst r
    exact bad
  rw [block_code_actual,tag_of_answer]
  exact z _ hi

theorem left_job_group (a : Environment) (q : Fin a.m.a.J)
    (x : Wires a.m.a a.m.d→Bool) :
    (a.leftJob q x).g=a.m.group false q x := by
  unfold Environment.leftJob
  dsimp only
  split <;> rfl

theorem retype_zero {p e q f : Nat} (hp : p=q) (he : e=f) :
    retypeJet hp he (0 : Jet p e)=0 := by
  cases hp
  cases he
  rfl

/-- Every spare address emitted by the padded binary encoding contributes
zero to the actual native contraction, not just to an abstract sum. -/
theorem mode_invalid_zero (a : Environment) (x : Wires a.m.a a.m.d→Bool)
    (q : Slot a.m.a) (bad : a.m.decoded x q=none) :
    (∏ i : Fin (a.graph.V+a.graph.H), a.dataValue x i)=0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd a.m.a.J q.1))
  change a.dataValue x (Fin.castAdd a.m.a.J q.1)=0
  rw [Environment.dataValue,Fin.addCases_left]
  have no : (a.leftJob q.1 x).valid=false := by
    change (a.leftJob q.1 x).g.result.headD false=false
    rw [left_job_group,mode_invalid_left a.m x q bad]
    rfl
  simp [leftValue,no,retype_zero]

#print axioms left_slot_for
#print axioms mode_invalid_left
#print axioms mode_invalid_zero
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata


