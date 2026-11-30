import NativeModeRightFactor
import NativeModeFoundation
import NativeModeSelectedZip

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeModeJetResponse NativeDescriptorMonomials
open Menu (Wires)

def rightOriginMask (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    Finset (Fin (rightGroupOrdered (rightSourceBucket (a.inp g))).length) :=
  Finset.univ.filter (fun i => (a.rightJob g (encodedRoot a.m w)).mask[i.val]?.getD false)

theorem right_valid_encoded (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    (a.rightJob g (encodedRoot a.m w)).valid=true := by
  have hg : (a.rightJob g (encodedRoot a.m w)).g=a.m.group true g (encodedRoot a.m w) := by
    unfold Environment.rightJob
    dsimp only
    split <;> rfl
  unfold NativeGroupedVariable.Job.valid
  simp [hg,genuine_group_support]

/-- On an accepted encoded choice the actual right callback charges distinct
original variable indices, not occurrences, and correctly handles an empty block. -/
theorem actual_right_source_value (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    rightValue (a.rightJob g (encodedRoot a.m w)) =
    (2 : Jet (a.rightJob g (encodedRoot a.m w)).p (a.rightJob g (encodedRoot a.m w)).ell) ^
      ((rightSourceBucket (a.inp g)).varsBlock.set.card -
        ((rightOriginMask a w g).image
          (fun i => ((rightGroupOrdered (rightSourceBucket (a.inp g))).get i).2)).card) := by
  classical
  let s := a.inp g
  let x := encodedRoot a.m w
  have valid := right_valid_encoded a w g
  by_cases h : 0 < (rightSourceBucket s).varsBlock.set.card
  · let b : RightNonempty := ⟨rightSourceBucket s,h⟩
    let A := rightData s x a.p (a.d+1) h
    have cast_dim := rightOriginalCount s x
    have hj : a.rightJob g x = A := by
      change (if h : 0 < (rightSourceBucket s).varsBlock.set.card then
        rightData s x a.p (a.d+1) h
        else rightDataEmpty s x a.p (a.d+1) (Nat.eq_zero_of_not_pos h)) = A
      rw [dif_pos h]
    have hv : A.valid = true := by
      change (a.rightJob g x).valid = true at valid
      exact hj ▸ valid
    have hm (i : Nat) : (a.rightJob g (encodedRoot a.m w)).mask[i]?.getD false =
        A.mask[i]?.getD false := congrArg (fun z : NativeGroupedVariable.Job => z.mask[i]?.getD false) hj
    have hi : A.chosen.image A.v = (rightOriginMask a w g).image b.v := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp hj
        refine Finset.mem_image.mpr ⟨Fin.cast cast_dim.symm i, ?_, hi'⟩
        simpa only [NativeGroupedVariable.Job.chosen, rightOriginMask, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_cast, hm] using hi
      · intro hj
        obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp hj
        refine Finset.mem_image.mpr ⟨Fin.cast cast_dim i, ?_, ?_⟩
        · simpa only [NativeGroupedVariable.Job.chosen, rightOriginMask, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_cast, hm] using hi
        · change b.v (Fin.cast cast_dim.symm (Fin.cast cast_dim i)) = j
          simpa using hi'
    have hc := right_card_exact b (rightOriginMask a w g)
    have hn : A.n = (rightSourceBucket s).varsBlock.set.card := b.more_eq
    rw [show a.rightJob g (encodedRoot a.m w) = A from hj]
    change rightValue A = _
    simp only [rightValue,hv,if_true]
    change (2:Jet a.p (a.d+1))^(A.n-(A.chosen.image A.v).card) = _
    rw [hi,hc,hn]
    rfl
  · have hh : ¬ 0 < (rightSourceBucket (a.inp g)).varsBlock.set.card := h
    have h0 : (rightSourceBucket s).varsBlock.set.card = 0 := Nat.eq_zero_of_not_pos h
    let A := rightDataEmpty s x a.p (a.d+1) h0
    have hj : a.rightJob g x = A := by
      change (if h : 0 < (rightSourceBucket s).varsBlock.set.card then
        rightData s x a.p (a.d+1) h
        else rightDataEmpty s x a.p (a.d+1) (Nat.eq_zero_of_not_pos h)) = A
      rw [dif_neg h]
    have hv : A.valid = true := by
      change (a.rightJob g x).valid = true at valid
      exact hj ▸ valid
    have hz : rightValue A=1 := by
      simp only [rightValue,hv,if_true]
      change (2:Jet a.p (a.d+1))^(0-_) = 1
      simp
    rw [show a.rightJob g (encodedRoot a.m w) = A from hj]
    change rightValue A = (2:Jet a.p (a.d+1))^((rightSourceBucket s).varsBlock.set.card-_)
    rw [hz]
    simp [h0]

#print axioms right_valid_encoded
#print axioms actual_right_source_value
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata

