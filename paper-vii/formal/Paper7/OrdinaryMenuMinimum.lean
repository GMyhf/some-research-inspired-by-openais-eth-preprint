import Paper7.OrdinaryMenuTwoPoints
/-! The minimum is taken over the unequal coordinates of the real two-point
promise. Identical short words never create a spurious small valuation.
The number of available word names need not have any a priori bound. -/
noncomputable section
namespace Paper7.OrdinaryMenuReceiver
open FinitePrecision FinitePrecision.SmithDigits
open scoped Classical
variable {I:Type} (width:I→ℕ) (value:(i:I)→Bool→Word (width i))
def distinguished (m:ℕ):Prop:=∃i,value i false≠value i true ∧ order (value i true-value i false)=m
def minimum (different:∃i,value i false≠value i true):ℕ:=Nat.find (p:=distinguished width value)
  (by obtain ⟨i,hi⟩:=different;exact ⟨_,i,hi,rfl⟩)
theorem minimum_spec (different:∃i,value i false≠value i true):
    distinguished width value (minimum width value different):=Nat.find_spec _
theorem minimum_le (different:∃i,value i false≠value i true) (i:I) (hi:value i false≠value i true):
    minimum width value different≤order (value i true-value i false):=Nat.find_min' _ ⟨i,hi,rfl⟩
theorem all_words (different:∃i,value i false≠value i true) (i:I):AgreeAt (minimum width value different) (value i):=by
  intro k fit lim
  by_cases he:value i false=value i true
  · rw [he]
  · let a:=value i true-value i false
    have dv:=lim.trans (minimum_le width value different i he)
    have h:=congrArg (narrow fit) (power_shift k a dv)
    have zero:((2:Word k)^k)=0:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^k)
    rw [map_mul,map_pow,map_ofNat,zero,zero_mul] at h
    have q:narrow fit (value i true)-narrow fit (value i false)=0:=by rw [←map_sub];exact h.symm
    exact (sub_eq_zero.mp q).symm

theorem sharp_minimum (different:∃i,value i false≠value i true):
    let m:=minimum width value different
    (∀i,AgreeAt m (value i)) ∧ ∃i,m<width i ∧
      (∀z∈[value i false,value i true],2^m∣(z-value i false).val) ∧
      ((↑((value i false-value i false).val/2^m):Word 1)=0 ∧ (↑((value i true-value i false).val/2^m):Word 1)=1):=by
  obtain ⟨i,hi,e⟩:=minimum_spec width value different
  refine ⟨all_words width value different,i,?_⟩
  rw [←e];exact sharp_two _ _ hi
end Paper7.OrdinaryMenuReceiver
#print axioms Paper7.OrdinaryMenuReceiver.sharp_minimum
