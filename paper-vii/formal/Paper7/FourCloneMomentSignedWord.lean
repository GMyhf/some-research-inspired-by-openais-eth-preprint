import Paper7.FourCloneMomentTenMenu
import Paper7.NativeIntegerCRTCentered

/-! Center the low word read from the original nested native ring.
The physical read already proved for natural scalars extends to all
signed integers using only the genuine characteristic equality. -/
noncomputable section
namespace Paper7.FourCloneMoment.PaperRing
open FinitePrecision
theorem signed_read (s p:ℕ) (z:ℤ):read s p (z:WordAt s p)=(z:Word p).val:=by
  let n:ℕ:=(z:Word p).val
  have gz:((2^p:ℕ):ℤ)∣(z-(n:ℤ)):=by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub (n:ℤ) z (2^p)).mp
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  obtain ⟨k,h⟩:=gz
  have eq_:(z:WordAt s p)=(n:WordAt s p):=by
    apply sub_eq_zero.mp
    rw [←Int.cast_natCast,←Int.cast_sub,h,Int.cast_mul,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,TenMenu.nil,zero_mul]
  rw [eq_,numeral];change ((z:Word p).val:Word p).val=_;rw [ZMod.natCast_zmod_val]
theorem centered (s p:ℕ) (z:ℤ) (room:2*z.natAbs<2^p):
    NativeIntegerCRT.centered (2^p) (read s p (z:WordAt s p))=z:=by
  rw [signed_read];apply NativeIntegerCRT.centered_unique _ _ z (ZMod.val_lt _) room
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub ((z:Word p).val:ℤ) z (2^p)).mp
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]
theorem ten (s M:ℕ) (nonzero:0<M) (z:ℤ) (height:z.natAbs≤2^(8*M)):
    NativeIntegerCRT.centered (2^(10*M)) (read s (10*M) (z:WordAt s (10*M)))=z:=by
  apply centered;apply (Nat.mul_le_mul_left 2 height).trans_lt
  rw [←pow_succ'];exact Nat.pow_lt_pow_right (by decide) (by omega)
end Paper7.FourCloneMoment.PaperRing
#print axioms Paper7.FourCloneMoment.PaperRing.centered
#print axioms Paper7.FourCloneMoment.PaperRing.ten
