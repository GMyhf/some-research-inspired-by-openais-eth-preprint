import Paper7.GlobalLayoutReply
import Paper7.AlgebraNativeFiniteOrder
import Paper7.AlgebraFrozenCoordinates
import Paper7.FourCloneMomentNativeWord
import Paper7.NativeIntegralCriterion

/-! The postprocessor takes the two constant power-basis coordinates
and reduces the actual rational numerator by its odd denominator.
The input root count never enters the postprocessor. -/
noncomputable section
namespace Paper7.GlobalLayout.Relation
open NativeShadow NativeNetwork NativeOrder TruncatedProbeMenu NativeCauchy Polynomial AlgebraCapacity
open scoped Polynomial Classical
def rationalWord (p:ℕ) (q:ℚ):FinitePrecision.Word p:=(q.num:FinitePrecision.Word p)*(q.den:FinitePrecision.Word p)⁻¹

theorem odd_denominator (q:ℚ) (h:q∈NativeIntegral.O):¬2∣q.den:=by
  have val:=NativeIntegral.val_of_mem h
  intro d
  have nd:¬2∣q.num.natAbs:=by intro ev;have e:=Nat.dvd_gcd ev d;rw [q.reduced.gcd_eq_one] at e;omega
  have pos:=one_le_padicValNat_of_dvd q.den_ne_zero d
  change 0≤(padicValNat 2 q.num.natAbs:ℤ)-(padicValNat 2 q.den:ℤ) at val
  rw [padicValNat.eq_zero_of_not_dvd nd] at val;omega

theorem reduced (w:ℕ) (x:Base):rationalWord w (rationalMap x)=TruncatedProbeMenu.reduce w x:=by
  let q:=rationalMap x
  have den:q.den.Coprime (2^w):=(Nat.prime_two.coprime_iff_not_dvd.mpr (odd_denominator q ⟨x,rfl⟩)).symm.pow_right w
  have unit:IsUnit (q.den:FinitePrecision.Word w):=(ZMod.isUnit_iff_coprime ..).mpr den
  have base:x*(q.den:Base)=(q.num:Base):=by
    apply rationalMap_injective;rw [map_mul,map_natCast,map_intCast];exact Rat.mul_den_eq_num q
  have e:=congrArg (TruncatedProbeMenu.reduce w) base
  rw [map_mul,map_natCast,map_intCast] at e
  change (q.num:FinitePrecision.Word w)*(q.den:FinitePrecision.Word w)⁻¹=_
  rw [←e,mul_assoc,ZMod.mul_inv_of_unit _ unit,mul_one]

variable {f:Base[X]} (hf:f.Monic) (hd:0<f.natDegree) {ell p:ℕ}
abbrev RootOrder:=numericOrder hf hd ell
abbrev RootNet (f:Base[X]) (ell:ℕ):=Net (Coeff f ell)
def countAnswer {N:RootNet f ell} (z:Reply (Coeff f ell) N p):ℕ:=
    (rationalWord (p+1) (uv (hf.map rationalMap) ell 0 0
      (decode (twoBasis hf hd ell) (numericOrder hf hd ell) p z))).val

theorem const_coord {B:Type} [CommRing B] [Nontrivial B] {g:B[X]} (mon:g.Monic) (dg:0<g.natDegree)
    (ell:ℕ) (he:0<ell) (n:ℕ):
    uv mon ell 0 0 (n:Jet (AdjoinRoot g) ell)=(n:B):=by
  letI:Nontrivial (AdjoinRoot g):=nontrivial_of_ne _ _ (adjoin_of_ne_zero mon dg (one_ne_zero (α:=B)))
  have outer:0<((X:(AdjoinRoot g)[X])^ell).natDegree:=by simpa using he
  have eq:(n:Jet (AdjoinRoot g) ell)=AdjoinRoot.of _ (AdjoinRoot.of g (n:B)):=by simp only [map_natCast]
  rw [uv,eq,FourCloneMoment.NativeWord.constant (monic_X_pow _) outer,FourCloneMoment.NativeWord.constant mon dg]

theorem exact_count {N:RootNet f ell} (he:0<ell) (z:Reply (Coeff f ell) N p)
    (legal:Legal (numericOrder hf hd ell) p z) (n:ℕ) (ordinary:contraction N=(n:Coeff f ell))
    (room:n<2^(p+1)):countAnswer hf hd z=n:=by
  obtain ⟨u,err⟩:=correct (twoBasis hf hd ell) (numericOrder hf hd ell) p z legal
  change decode _ _ p z=toRational f ell (contraction N)+(2:QCoeff f ell)^(p+1)*toRational f ell u at err
  let xx:=uv (hf.map rationalMap) ell 0 0 (decode (twoBasis hf hd ell) (numericOrder hf hd ell) p z)
  let e:=uv hf ell 0 0 u
  have scale (v:QCoeff f ell):(2:QCoeff f ell)^(p+1)*v=(2^(p+1):ℕ) • v:=by simp
  have eq:=congrArg (uvAdd (hf.map rationalMap) ell 0 0) err
  rw [map_add,scale,map_nsmul] at eq
  change xx=uv (hf.map rationalMap) ell 0 0 (toRational f ell (contraction N))+(2^(p+1):ℕ) • uv (hf.map rationalMap) ell 0 0 (toRational f ell u) at eq
  rw [uv_rational hf ell 0 0 (contraction N),uv_rational hf ell 0 0 u,ordinary,const_coord hf hd ell he,map_natCast] at eq
  have xq:xx=rationalMap ((n:Base)+(2:Base)^(p+1)*e):=by simpa only [map_add,map_mul,map_pow,map_ofNat,map_natCast,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,e] using eq
  change (rationalWord (p+1) xx).val=n
  rw [xq,reduced,map_add,map_mul,map_pow,map_ofNat,map_natCast]
  have zero:(2:FinitePrecision.Word (p+1))^(p+1)=0:=by exact_mod_cast (ZMod.natCast_self (2^(p+1)))
  rw [zero,zero_mul,add_zero,ZMod.val_natCast,Nat.mod_eq_of_lt room]
end Paper7.GlobalLayout.Relation
#print axioms Paper7.GlobalLayout.Relation.exact_count
