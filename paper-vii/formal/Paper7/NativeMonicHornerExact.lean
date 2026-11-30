import Paper7.NativeMonicHornerFile

namespace Paper7.NativeMonicHorner
open NativeBinary FinitePrecision Polynomial PermissionCompanion
open scoped Polynomial

def precision (b f len:ℕ):ℕ:=b+len*(f+2)+2

theorem exact_coordinate (c:Fin (n+1)→ℤ) (b f len:ℕ) (z:ℕ→ℤ)
    (fc:∀i,(c i).natAbs≤2^f) (zc:∀j<len,(z j).natAbs≤2^b) (i:Fin (n+1)):
    NativeIntegerCRT.centered (2^precision b f len)
      ((reduce c ((List.range len).map z) i:Word (precision b f len)).val)=
        reduce c ((List.range len).map z) i:=by
  let x:=reduce c ((List.range len).map z) i
  have bound:x.natAbs<2^(b+len*(f+2)+1):=by
    have h:=binary_bound c f b fc ((List.range len).map z) (by
      intro a ha
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ha
      exact zc j (List.mem_range.mp hj)) i
    simpa only [List.length_map,List.length_range] using h
  have symmetric:2*x.natAbs<2^precision b f len:=by
    have h:=Nat.mul_lt_mul_of_pos_left bound (by decide:0<2)
    simpa only [precision,show b+len*(f+2)+2=(b+len*(f+2)+1)+1 by omega,pow_succ,Nat.mul_comm 2] using h
  have div:((2^precision b f len:ℕ):ℤ)∣x-((x:Word (precision b f len)).val:ℤ):=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]
  exact NativeIntegerCRT.centered_unique _ _ x (ZMod.val_lt _) symmetric div

theorem original_polynomial (f:ℤ[X]) (monic:f.Monic) (degree:f.natDegree=n+1)
    (P:ℤ[X]) (len:ℕ) (large:P.natDegree<len):
    aeval (AdjoinRoot.root f)
      (poly (reduce (PermissionCompanionPolynomial.coeffs (n:=n) f) ((List.range len).map P.coeff)))=
        aeval (AdjoinRoot.root f) P:=arbitrary_monic f monic degree P len large

theorem original_clock (A e w n len:ℕ) (c:Fin (n+1)→ℤ) (z:ℕ→ℤ):
    A*((source w n len c z).1+1)^e≤A*17^e*(w+n+len+2)^(2*e):=by
  rw [source_length]
  have product:(n+1+len)*w≤(w+n+len+2)^2:=by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have linear:w+n+len+1≤(w+n+len+2)^2:=by nlinarith
  have small:8*(w+n+len+(n+1+len)*w+1)+1≤17*(w+n+len+2)^2:=by omega
  calc
    A*(8*(w+n+len+(n+1+len)*w+1)+1)^e≤A*(17*(w+n+len+2)^2)^e:=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left small e)
    _=A*17^e*(w+n+len+2)^(2*e):=by rw [mul_pow,←pow_mul];ring

end Paper7.NativeMonicHorner
#print axioms Paper7.NativeMonicHorner.exact_coordinate
#print axioms Paper7.NativeMonicHorner.original_clock
