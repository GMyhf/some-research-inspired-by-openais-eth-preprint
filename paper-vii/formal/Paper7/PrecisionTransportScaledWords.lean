import Paper7.PrecisionTransportPublicPole

/-! Remove just the denominator's public power of two. The resulting
signed odd denominator is inverted by the real Newton word recurrence.
Its product is the scalar consumed by every private Hermite row. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile
open NativeMesh NativeDfsSchedule.Point.Menu NativeBinary FinitePrecision NativeCauchy TruncatedProbeMenu
open scoped BigOperators Classical
def divisor (W:ℕ) (y:ℤ):ℤ:=2^(scan W y.natAbs)
def normalized (W A:ℕ) (x y:ℤ):ℤ×ℤ:=((2^A*x)/divisor W y,y/divisor W y)
theorem facts (W A:ℕ) (x y:ℤ) (yn:y≠0) (xs:x.natAbs<2^W) (ys:y.natAbs<2^W) (cut:evaluatedPole W x y≤A):
    let d:=divisor W y;let v:=normalized W A x y
    d≠0 ∧ v.1*d=2^A*x ∧ v.2*d=y ∧ ¬(2:ℤ)∣v.2:=by
  let m:=padicValNat 2 y.natAbs;let d:ℤ:=2^m
  have D:divisor W y=d:=congrArg (fun i=>(2:ℤ)^i) (scan_value W _ (Int.natAbs_ne_zero.mpr yn) ys)
  have dv:d∣y:=by
    change (2:ℤ)^m∣y;rw [←Nat.cast_ofNat (R:=ℤ) (n:=2),←Nat.cast_pow,Int.natCast_dvd]
    exact pow_padicValNat_dvd
  have mult:d∣2^A*x:=by
    by_cases nothing:x=0
    · rw [nothing,mul_zero];exact dvd_zero _
    · let k:=padicValNat 2 x.natAbs
      have orders:m-k≤A:=by simpa only [evaluatedPole,if_neg nothing,scan_value W _ (Int.natAbs_ne_zero.mpr yn) ys,scan_value W _ (Int.natAbs_ne_zero.mpr nothing) xs] using cut
      have xdiv:(2:ℤ)^k∣x:=by
        rw [←Nat.cast_ofNat (R:=ℤ) (n:=2),←Nat.cast_pow,Int.natCast_dvd];exact pow_padicValNat_dvd
      apply dvd_trans (pow_dvd_pow (2:ℤ) (show m≤A+k by omega))
      rw [pow_add];exact mul_dvd_mul_left _ xdiv
  have outer:¬(2:ℤ)∣y/d:=by
    rintro ⟨z,hz⟩
    have dbig:(2:ℤ)^(m+1)∣y:=⟨z,by calc
      y=(y/d)*d:=(Int.ediv_mul_cancel dv).symm
      _=2^(m+1)*z:=by rw [hz,pow_succ];change 2*z*2^m=2^m*2*z;ring⟩
    rw [←Nat.cast_ofNat (R:=ℤ) (n:=2),←Nat.cast_pow,Int.natCast_dvd] at dbig
    have up:=(padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr yn)).mp dbig;change m+1≤m at up;omega
  dsimp only [normalized];rw [D]
  exact ⟨pow_ne_zero _ (by decide),Int.ediv_mul_cancel mult,Int.ediv_mul_cancel dv,outer⟩
theorem scalar_product {a u M:ℕ} (i:Index a u M) (W:ℕ) (xs:(left (M:=M) i.1 i.2.val).natAbs<2^W)
    (ys:(right (M:=M) i.1 i.2.val).natAbs<2^W):
    let x:=left (M:=M) i.1 i.2.val;let y:=right (M:=M) i.1 i.2.val;let B:=budget a u M;let v:=normalized W B x y
    scaled i*(v.2:Base)=(v.1:Base) ∧ (2:ℤ)∣1-v.2:=by
  intro x y B v;have ny:y≠0:=nonzero _ _
  have priced:evaluatedPole W x y≤B:=(computed W x y ny xs ys).trans_le ((ratio i.1 i.2) ▸ pole_budget i)
  obtain ⟨nz,hx,hy,odd_⟩:=facts W B x y ny xs ys priced
  have even (z:ℤ) (h:¬(2:ℤ)∣z):(2:ℤ)∣1-z:=by omega
  refine ⟨?_,even v.2 odd_⟩
  apply rationalMap_injective
  rw [map_mul,map_intCast,map_intCast,scaled_spec,ratio]
  have dx:((divisor W y:ℤ):ℚ)≠0:=by exact_mod_cast nz
  have dy:(y:ℚ)≠0:=by exact_mod_cast ny
  have h1:(v.1:ℚ)*(divisor W y:ℚ)=(2:ℚ)^B*(x:ℚ):=by exact_mod_cast hx
  have h2:(v.2:ℚ)*(divisor W y:ℚ)=(y:ℚ):=by exact_mod_cast hy
  change (2:ℚ)^B*((x:ℚ)/(y:ℚ))*(v.2:ℚ)=(v.1:ℚ)
  apply mul_right_cancel₀ dx
  rw [mul_assoc _ (v.2:ℚ),h2,h1];field_simp
theorem scaled_word {a u M w:ℕ} (i:Index a u M) (W:ℕ)
    (xs:(left (M:=M) i.1 i.2.val).natAbs<2^W) (ys:(right (M:=M) i.1 i.2.val).natAbs<2^W)
    {R:Type} [CommRing R] (κ:Base→+*R) (two:(2:R)^w=0):
    let v:=normalized W (budget a u M) (left (M:=M) i.1 i.2.val) (right (M:=M) i.1 i.2.val)
    (v.1:R)*PermissionCoordinateUnit.lift (v.2:R) w 1=κ (scaled i):=by
  intro v;obtain ⟨h,⟨t,eq_⟩⟩:=scalar_product i W xs ys
  have mul:κ (scaled i)*(v.2:R)=(v.1:R):=by simpa only [map_mul,map_intCast] using congrArg κ h
  have eqZ:(1:ℤ)-v.2=2*t:=eq_
  have even:(1:R)-(v.2:R)=2*(t:R):=by
    simpa only [Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat] using congrArg (fun z:ℤ=>(z:R)) eqZ
  have gone:((1:R)-(v.2:R))^w=0:=by rw [even,mul_pow,two,zero_mul]
  have h0:=PermissionCoordinateUnit.residual (v.2:R) 1 w
  rw [mul_one,pow_eq_zero_of_le Nat.lt_two_pow_self.le gone] at h0
  rw [←mul,mul_assoc,(sub_eq_zero.mp h0).symm,mul_one]
end Paper7.NativeRow.PublicFile
#print axioms Paper7.NativeRow.PublicFile.scaled_word
