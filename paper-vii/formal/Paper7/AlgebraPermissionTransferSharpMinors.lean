import Paper7.AlgebraPermissionTransferReadBudget

/-! The actual minors in all the Gram and replacement runs have
the original order d((h+1)^2+log d), including the larger cross
products before their exact division. -/
namespace Paper7.PermissionTransferSharpMinors
open PermissionTransferRank PermissionTransferTables PermissionTransferSolver PermissionTransferCoefficientHeight PermissionGaussianWidth

theorem log_rows (h:ℕ):Nat.clog 2 (Fintype.card (Sample h))≤3*(h+1):=by
  apply (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr
  rw [(sizes h).1,show 3*(h+1)=(h+1)*3 by ring,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
theorem gram_bits (h:ℕ):gramBits h≤90*(h+1)^2:=by
  have r:=log_rows h
  unfold gramBits inputBits PermissionTransferHeight.bits
  nlinarith only [r,Nat.zero_le h,Nat.zero_le (h^2)]
theorem sharp (h:ℕ):width (ncol h) (gramBits h)≤(ncol h)*(90*(h+1)^2+Nat.clog 2 (ncol h)):=by
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (gram_bits h) _)

theorem all (h:ℕ):
    ∃W≤(ncol h)*(90*(h+1)^2+Nat.clog 2 (ncol h)),
      Safe W (ncol h) (gramTable (prepare h)) 1 ∧
      ∀j:Fin (ncol h),Safe W (ncol h) (replace (gramTable (prepare h)) (prepare h).identity j) 1:=
  ⟨_,sharp h,gram_width h,replacement_width h⟩

#print axioms all
end Paper7.PermissionTransferSharpMinors
