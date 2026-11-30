import NativeModeDigits
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal

def modeIndex (J w : Nat) :
    (Fin J × Fin J) × Fin w ≃ Fin (w*(J*J)) :=
  ((finProdFinEquiv.prodCongr (Equiv.refl (Fin w))).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm _ _))

theorem index_value {J w : Nat} (q : Fin J × Fin J) (t : Fin w) :
    (modeIndex J w (q,t)).val=w*(q.1.val*J+q.2.val)+t.val := by
  change t.val+w*(q.2.val+J*q.1.val)=_
  ring

def physicalMode (a : ModeBuffer) : Word (Fin a.J × Fin a.J) a.K :=
  fun q i=>a.bits.get (Fin.cast a.fit.symm (modeIndex a.J a.width (q,i)))

theorem exact_physical_digit (a : DegreeSlot) :
    a.digit.bits=List.ofFn (physicalMode a.m (a.g,a.h)) := by
  apply List.ext_get
  · rw [List.length_ofFn]
    exact a.digit.size
  · intro i h1 h2
    change ((a.m.bits.drop a.start).take a.m.width).get ⟨i,h1⟩ = _
    simp only [List.get_eq_getElem,List.getElem_take,List.getElem_drop,
      List.getElem_ofFn,physicalMode,Fin.coe_cast,index_value,DegreeSlot.start,
      Nat.add_comm]
/-- The physical least-significant-first mode bits are decoded as exactly
the same row-major mode vector used by the combinatorial support-sum. -/
theorem reads_physical_mode (a : DegreeSlot) :
    lowNum a.digit.bits=readMode (physicalMode a.m) (a.g,a.h) := by
  rw [exact_physical_digit]
  rfl

def modePerm (J K : Nat) :
    (Fin (digitWidth K*(J*J))→Bool) ≃ Word (Fin J × Fin J) K where
  toFun f q i := f (modeIndex J (digitWidth K) (q,i))
  invFun w i :=
    let x := (modeIndex J (digitWidth K)).symm i
    w x.1 x.2
  left_inv f := by
    funext i
    change f (modeIndex J (digitWidth K) ((modeIndex J (digitWidth K)).symm i))=f i
    rw [Equiv.apply_symm_apply]
  right_inv w := by
    funext q i
    change w (((modeIndex J (digitWidth K)).symm
      (modeIndex J (digitWidth K) (q,i))).1) (((modeIndex J (digitWidth K)).symm
      (modeIndex J (digitWidth K) (q,i))).2)=w q i
    rw [Equiv.symm_apply_apply]

def sweptModeEquiv (J K : Nat) :
    Fin (2^(digitWidth K*(J*J))) ≃ Word (Fin J × Fin J) K :=
  (nativeMasks (digitWidth K*(J*J))).trans (modePerm J K)

theorem actual_swept_mode (a : ModeBuffer) (j : Fin (2^(digitWidth a.K*(a.J*a.J))))
    (h : a.bits = Paper7.NativeDfsLeaf.MaskFile.mask (digitWidth a.K*(a.J*a.J)) j.val) :
    physicalMode a = sweptModeEquiv a.J a.K j := by
  funext q i
  unfold physicalMode
  simp only [List.get_eq_getElem,h,Paper7.NativeDfsLeaf.MaskFile.mask,
    Paper7.NativeBinary.low_digits,List.getElem_ofFn,Fin.coe_cast]; rfl

#print axioms modePerm
#print axioms actual_swept_mode
#print axioms index_value
#print axioms exact_physical_digit
#print axioms reads_physical_mode
end SharpETH.Compact.ModeTraversal
