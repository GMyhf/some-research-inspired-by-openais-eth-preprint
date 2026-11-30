import Paper7.AlgebraPermissionGaussianSignedWord

/-! A source word may be truncated or sign-extended, bit by bit, to a
common target width. All low bits are compared through the actual
quotient map, including negative integer representatives. -/
namespace Paper7.PermissionExposedSignedDigits
open FinitePrecision PermissionGaussianSignedWord

theorem lower (z:ℤ) (w j:ℕ) (hj:j<w):
    (z:Word w).val.testBit j=(z:Word (j+1)).val.testBit j:=by
  let f:Word w→+*Word (j+1):=ZMod.castHom (pow_dvd_pow 2 hj) _
  have rep:((z:Word w).val:Word (j+1))=(z:Word (j+1)):=by
    calc _=f ((z:Word w).val:Word w):=(map_natCast f _).symm
         _=f (z:Word w):=congrArg f (ZMod.natCast_zmod_val _)
         _=_:=map_intCast f _
  have nat_:=(congrArg ZMod.val rep)
  rw [ZMod.val_natCast] at nat_
  have b:=congrArg (fun x:ℕ=>x.testBit j) nat_
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true (Nat.lt_succ_self _),Bool.true_and] using b

theorem extension (z:ℤ) (k w j:ℕ) (small:z.natAbs<2^k) (bound:j<w):
    (z:Word w).val.testBit j=
      if j<k+1 then (z:Word (k+1)).val.testBit j else (z:Word (k+1)).val.testBit k:=by
  rw [lower z w j bound]
  by_cases early:j<k+1
  · rw [if_pos early,lower z (k+1) j early]
  · rw [if_neg early,high k z small,high j z (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

#print axioms lower
#print axioms extension
end Paper7.PermissionExposedSignedDigits
