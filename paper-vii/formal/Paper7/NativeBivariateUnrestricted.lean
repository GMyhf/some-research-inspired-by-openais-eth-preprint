import Paper7.NativeBivariateQuotient

/-! Truncation also covers the empty vertex family. Extra coefficient rows
are zero, so no lower bound on the vertex count is needed. -/
noncomputable section
namespace Paper7.NativeBivariate
open Polynomial PermissionCompanion NativeBinary FinitePrecision
open scoped Polynomial BigOperators
variable {S:Type} [CommRing S] [Algebra ℤ S]

omit [Algebra ℤ S] in
theorem truncated_all (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (u z:S)
    (nilpotent:z^ell=0):
    (∑t∈Finset.range ell,(∑j∈Finset.range (v*(e-1)+1),(coefficient c j t:S)*u^j)*z^t)=value c u z:=by
  by_cases large:ell≤v*(ell-1)+1
  · exact truncated c u z large nilpotent
  · have small:v*(ell-1)+1≤ell:=by omega
    rw [←coefficient_sum c u z,Finset.sum_comm]
    simp only [Finset.sum_mul]
    symm
    apply Finset.sum_subset (Finset.range_mono small)
    intro t _ outside
    have lo:v*(ell-1)<t:=by simpa only [Finset.mem_range,not_lt] using outside
    apply Finset.sum_eq_zero
    intro j _
    rw [coefficient_zero c j t (Or.inr lo)]
    simp only [Int.cast_zero,zero_mul]

theorem reduced_truncated_all (c:Fin v→(Fin M→Bool)→Fin (n+1)→Fin ell→ℤ)
    (d:Fin (n+1)→ℤ) (u z:S) (relation:aeval u (modulus d)=0)
    (nilpotent:z^ell=0):
    (∑t∈Finset.range ell,
      aeval u (poly (NativeMonicHorner.reduce d ((List.range (v*n+1)).map (fun j=>coefficient c j t))))*z^t)=
      value c u z:=by
  simp_rw [row_value d u relation]
  simpa only [Nat.add_sub_cancel] using truncated_all c u z nilpotent

theorem quotient_all (c:Fin v→(Fin M→Bool)→Fin (n+1)→Fin ell→ℤ)
    (f:ℤ[X]) (monic:f.Monic) (degree:f.natDegree=n+1)
    (u z:S) (relation:aeval u f=0) (nilpotent:z^ell=0)
    (p:ℕ) (characteristic:(2:S)^p=0):
    (∑t∈Finset.range ell,∑i:Fin (n+1),
      (((NativeMonicHorner.reduce (PermissionCompanionPolynomial.coeffs (n:=n) f)
        ((List.range (v*n+1)).map (fun j=>(contraction (v*n+1) c).coeff ((v*n+1)*t+j))) i:Word p).val:ℕ):S)*u^i.val*z^t)=
      value c u z:=by
  simp_rw [word_cast p _ characteristic,row_original]
  have rel:aeval u (modulus (PermissionCompanionPolynomial.coeffs (n:=n) f))=0:=by
    rw [PermissionCompanionPolynomial.modulus f monic degree]
    exact relation
  have result:=reduced_truncated_all c (PermissionCompanionPolynomial.coeffs (n:=n) f) u z rel nilpotent
  simp_rw [poly_value,Finset.sum_mul] at result
  exact result

end Paper7.NativeBivariate
#print axioms Paper7.NativeBivariate.quotient_all
