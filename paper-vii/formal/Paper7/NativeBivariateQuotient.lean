import Paper7.NativeBivariateOriginalPost

namespace Paper7.NativeBivariate
open Polynomial PermissionCompanion NativeBinary FinitePrecision
open scoped Polynomial BigOperators

variable {S:Type} [CommRing S] [Algebra ℤ S]

omit [Algebra ℤ S] in
theorem word_cast (p:ℕ) (a:ℤ) (characteristic:(2:S)^p=0):
    (((a:Word p).val:ℕ):S)=(a:S):=by
  have hz:((a-((a:Word p).val:ℤ):ℤ):Word p)=0:=by
    rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]
  have hd:=((ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^p)).mp hz)
  obtain ⟨q,hq⟩:=hd
  have cast_:=congrArg (fun z:ℤ=>(z:S)) hq
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,characteristic,zero_mul] at cast_
  exact (sub_eq_zero.mp cast_).symm

theorem poly_value (a:Fin (n+1)→ℤ) (u:S):
    aeval u (poly a)=∑i:Fin (n+1),(a i:S)*u^i.val:=by
  rw [poly,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,aeval_C,map_pow,aeval_X]
  exact congrArg (fun a:S=>a*u^i.val) (map_intCast (algebraMap ℤ S) (a i))

theorem original_quotient (c:Fin v→(Fin M→Bool)→Fin (n+1)→Fin ell→ℤ)
    (f:ℤ[X]) (monic:f.Monic) (degree:f.natDegree=n+1)
    (u z:S) (relation:aeval u f=0) (nilpotent:z^ell=0)
    (large:ell≤v*(ell-1)+1) (p:ℕ) (characteristic:(2:S)^p=0):
    (∑t∈Finset.range ell,∑i:Fin (n+1),
      (((NativeMonicHorner.reduce (PermissionCompanionPolynomial.coeffs (n:=n) f)
        ((List.range (v*n+1)).map (fun j=>(contraction (v*n+1) c).coeff ((v*n+1)*t+j))) i:Word p).val:ℕ):S)*u^i.val*z^t)=
      value c u z:=by
  simp_rw [word_cast p _ characteristic,row_original]
  have rel:aeval u (modulus (PermissionCompanionPolynomial.coeffs (n:=n) f))=0:=by
    rw [PermissionCompanionPolynomial.modulus f monic degree]
    exact relation
  have result:=reduced_truncated c (PermissionCompanionPolynomial.coeffs (n:=n) f) u z rel large nilpotent
  simp_rw [poly_value,Finset.sum_mul] at result
  exact result

end Paper7.NativeBivariate
#print axioms Paper7.NativeBivariate.original_quotient
