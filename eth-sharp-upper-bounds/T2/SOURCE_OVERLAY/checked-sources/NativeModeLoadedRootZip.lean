import NativeModeOriginZip
import NativeModeFoundation

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata

theorem loaded_left_support_zip (a : Environment) (w : Choices a.m) (i : Fin a.m.a.J) :
    (NativeDescriptorMonomials.groupOrdered (leftSourceBucket ⟨a.m,i⟩)).zip
      (a.leftJob i (encodedRoot a.m w)).mask =
    (List.finRange (a.m.more false i+1)).flatMap (fun j=>
      (a.m.originalList (a.m.slot false i j)).zip (w (a.m.slot false i j)).bits) := by
  let x := encodedRoot a.m w
  let job := a.leftJob i x
  have actual : job.g = a.m.group false i x := by
    unfold job Environment.leftJob
    dsimp only
    split <;> rfl
  have valid : job.valid=true := by
    unfold NativeGroupedTests.Job.valid
    simp [actual,x,genuine_group_support]
  have mask : job.mask=(a.m.group false i x).result.tail := by
    unfold NativeGroupedTests.Job.mask
    rw [if_pos valid,actual]
  change (NativeDescriptorMonomials.groupOrdered (leftSourceBucket ⟨a.m,i⟩)).zip job.mask=_
  rw [mask]
  have e := native_origin_zip a.m w false i
  dsimp only at e
  rw [source_left_concat] at e
  exact e

theorem loaded_right_support_zip (a : Environment) (w : Choices a.m) (i : Fin a.m.a.J) :
    (NativeDescriptorMonomials.rightGroupOrdered (rightSourceBucket ⟨a.m,i⟩)).zip
      (a.rightJob i (encodedRoot a.m w)).mask =
    (List.finRange (a.m.more true i+1)).flatMap (fun j=>
      (a.m.originalList (a.m.slot true i j)).zip (w (a.m.slot true i j)).bits) := by
  let x := encodedRoot a.m w
  let job := a.rightJob i x
  have actual : job.g = a.m.group true i x := by
    unfold job Environment.rightJob
    dsimp only
    split <;> rfl
  have valid : job.valid=true := by
    unfold NativeGroupedVariable.Job.valid
    simp [actual,x,genuine_group_support]
  have mask : job.mask=(a.m.group true i x).result.tail := by
    unfold NativeGroupedVariable.Job.mask
    rw [if_pos valid,actual]
  change (NativeDescriptorMonomials.rightGroupOrdered (rightSourceBucket ⟨a.m,i⟩)).zip job.mask=_
  rw [mask]
  have e := native_origin_zip a.m w true i
  dsimp only at e
  rw [source_right_concat] at e
  exact e

/-- Independent endpoint orders can attach degree-one rank zero to
different edges. Equal lengths and binomial ranges do not fix this. -/
theorem crossed_edges_rank_zero_order :
    ([(0,1),(1,0)] : List (Nat×Nat)).zip [true,false] ≠
      ([(1,0),(0,1)] : List (Nat×Nat)).zip [true,false] := by decide

#print axioms loaded_left_support_zip
#print axioms loaded_right_support_zip
#print axioms crossed_edges_rank_zero_order
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
