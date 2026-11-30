import Paper7.OrdinaryMenuPath
import Paper7.FinitePrecisionSmithDigits
/-! Subtract the public value at the first promise point. The exact common
power of two is legal on both points; its real quotient has opposite low bits. -/
namespace Paper7.OrdinaryMenuReceiver
open FinitePrecision FinitePrecision.SmithDigits

theorem sharp_two {p:ℕ} (x y:Word p) (different:x≠y):
    let m:=order (y-x)
    m<p ∧ (∀z∈[x,y],2^m∣(z-x).val) ∧
      ((↑((x-x).val/2^m):Word 1)=0 ∧ (↑((y-x).val/2^m):Word 1)=1):=by
  dsimp only
  have nz:y-x≠0:=sub_ne_zero.mpr different.symm
  have hp:order (y-x)<p:=lt_of_le_of_ne (order_le _ _) (mt (order_eq_precision _).mp nz)
  have q:=divided_odd (y-x) nz
  refine ⟨hp,?_,by simp,?_⟩
  · intro z hz;simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · simp
    · exact (pow_dvd_iff_le p _ _ hp.le).mpr le_rfl
  · obtain ⟨n,hn⟩:=q
    apply ZMod.val_injective;rw [ZMod.val_natCast]
    change ((y-x).val/2^order (y-x))%2=1
    omega

theorem promised_quotient {a k:ℕ} (x y:Word (a+(k+1))) (attains:order (y-x)=a) (different:x≠y):
    (∀z∈[x,y],2^a∣(z-x).val) ∧
    narrow (Nat.le_add_left 1 k) (publicShift (k+1) a (x-x))=0 ∧
    narrow (Nat.le_add_left 1 k) (publicShift (k+1) a (y-x))=1:=by
  have h:=sharp_two x y different
  dsimp only at h;rw [attains] at h
  simpa only [publicShift,map_natCast] using h.2

end Paper7.OrdinaryMenuReceiver
#print axioms Paper7.OrdinaryMenuReceiver.promised_quotient
