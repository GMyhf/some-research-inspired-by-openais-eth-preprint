import Paper7.NativeBivariateValue
import Paper7.NativeMonicHorner

namespace Paper7.NativeBivariate
open Polynomial PermissionCompanion
open scoped Polynomial BigOperators

variable {S:Type} [CommRing S] [Algebra ℤ S]

theorem formal_value (N:ℕ) (c:ℕ→ℤ) (u:S):
    aeval u (NativeMonicHorner.formal ((List.range N).map c))=
      ∑j∈Finset.range N,(c j:S)*u^j:=by
  rw [NativeMonicHorner.formal_range,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,aeval_C,map_pow,aeval_X]
  exact congrArg (fun a:S=>a*u^j) (map_intCast (algebraMap ℤ S) (c j))

theorem row_value (d:Fin (n+1)→ℤ) (u:S) (relation:aeval u (modulus d)=0)
    (N:ℕ) (c:ℕ→ℤ):
    aeval u (poly (NativeMonicHorner.reduce d ((List.range N).map c)))=
      ∑j∈Finset.range N,(c j:S)*u^j:=by
  rw [NativeMonicHorner.reduced_value d u relation,formal_value]

omit [Algebra ℤ S] in
theorem high_power (z:S) (ell t:ℕ) (nilpotent:z^ell=0) (large:ell≤t):z^t=0:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le large
  rw [pow_add,nilpotent,zero_mul]

omit [Algebra ℤ S] in
theorem truncated (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (u z:S)
    (large:ell≤v*(ell-1)+1) (nilpotent:z^ell=0):
    (∑t∈Finset.range ell,(∑j∈Finset.range (v*(e-1)+1),(coefficient c j t:S)*u^j)*z^t)=value c u z:=by
  rw [←coefficient_sum c u z,Finset.sum_comm]
  simp only [Finset.sum_mul]
  apply Finset.sum_subset (Finset.range_mono large)
  intro t ht outside
  have lo:ell≤t:=by simpa only [Finset.mem_range,not_lt] using outside
  apply Finset.sum_eq_zero
  intro j _
  rw [high_power z ell t nilpotent lo,mul_zero]

theorem reduced_truncated (c:Fin v→(Fin M→Bool)→Fin (n+1)→Fin ell→ℤ)
    (d:Fin (n+1)→ℤ) (u z:S) (relation:aeval u (modulus d)=0)
    (large:ell≤v*(ell-1)+1) (nilpotent:z^ell=0):
    (∑t∈Finset.range ell,
      aeval u (poly (NativeMonicHorner.reduce d ((List.range (v*n+1)).map (fun j=>coefficient c j t))))*z^t)=
      value c u z:=by
  simp_rw [row_value d u relation]
  simpa only [Nat.add_sub_cancel] using truncated c u z large nilpotent

end Paper7.NativeBivariate
#print axioms Paper7.NativeBivariate.reduced_truncated
