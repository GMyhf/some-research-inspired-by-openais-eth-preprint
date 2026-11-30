import Paper7.AlgebraPermissionCoordinateUnramified

/-! A public linear number of Newton rounds permits a unary loop
with no externally supplied logarithm. Once exact, every additional
round retains the same inverse. -/
namespace Paper7.PermissionJetInverseLength
open PermissionCoordinateUnit
variable {R:Type} [CommRing R]
theorem lift_more (x s:R) (k extra:ℕ) (correct:x*lift x k s=1):lift x (k+extra) s=lift x k s:=by
  induction extra with
  | zero=>rfl
  | succ t ih=>rw [Nat.add_succ,lift,ih,correct];ring
theorem padded (x:R) (n w ell:ℕ) (ok:x*inverse x n w ell=1):
    lift x (w+ell) (seed x n)=inverse x n w ell:=by
  let k:=Nat.clog 2 (w+ell)
  have h:k≤w+ell:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr Nat.lt_two_pow_self.le
  have eq:k+(w+ell-k)=w+ell:=by omega
  rw [←eq];exact lift_more x _ k _ ok
#print axioms padded
end Paper7.PermissionJetInverseLength
