import Paper7.NativeRationalLocalProgram

noncomputable section
namespace Paper7.NativeRationalLocalProgram
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  TruncatedProbeMenu NativeCauchy

def value (P b:ℕ) (A:ℤ) (D:ℕ):Word P:=
  let z:=(NativeRationalHalving.step^[b]) (D,2^b)
  ((z.2:Word P)*(A:Word P))*Ring.inverse (z.1:Word P)
def localized (b:ℕ) (A:ℤ) (D:ℕ):Base:=
  let z:=(NativeRationalHalving.step^[b]) (D,2^b)
  ((z.2:Base)*(A:Base))*Ring.inverse (z.1:Base)

theorem value_factor (P b t o:ℕ) (A:ℤ) (odd_:Odd o) (within:t≤b):
    value P b A (2^t*o)=((2:Word P)^(b-t)*(A:Word P))*Ring.inverse (o:Word P):=by
  simp only [value,NativeRationalHalving.after_bound b t o odd_ within,Nat.cast_pow,Nat.cast_ofNat]

theorem localized_factor (b t o:ℕ) (A:ℤ) (odd_:Odd o) (within:t≤b):
    localized b A (2^t*o)=NativeRational.localScaled b t A (o:ℤ):=by
  simp only [localized,NativeRationalHalving.after_bound b t o odd_ within,
    NativeRational.localScaled,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast]

theorem localized_rational (b:ℕ) (A:ℤ) (D:ℕ) (positive:0<D) (height:D≤2^b):
    rationalMap (localized b A D)=(2:ℚ)^b*((A:ℚ)/(D:ℚ)):=by
  obtain ⟨t,o,within,odd_,eq_,_⟩:=NativeRationalHalving.original b D positive height
  have oi:Odd (o:ℤ):=by exact_mod_cast odd_
  rw [eq_,localized_factor b t o A odd_ within,NativeRational.local_rational b t A o within oi]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast]

theorem local_reduction (P b:ℕ) (A:ℤ) (D:ℕ) (positive:0<D) (height:D≤2^b):
    value P b A D=reduce P (localized b A D):=by
  obtain ⟨t,o,within,odd_,eq_,_⟩:=NativeRationalHalving.original b D positive height
  have oi:Odd (o:ℤ):=by exact_mod_cast odd_
  rw [eq_,value_factor P b t o A odd_ within,localized_factor b t o A odd_ within,
    NativeRational.local_reduction P b t A o oi,Int.cast_natCast]

theorem canonical (b w num den d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (A:ℤ) (D:ℕ)
    (positive:0<D) (height:D≤2^b.eval v) (wide:b.eval v<w.eval v)
    (af:num.eval v+w.eval v≤d.eval v) (df:den.eval v+w.eval v≤d.eval v)
    (ab:view m (num.eval v) (w.eval v)=encode (w.eval v) (A:Word (w.eval v)))
    (db:view m (den.eval v) (w.eval v)=BitStream.low (w.eval v) D []):
    let out:=rows 0 m ((program b w num den d).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧
      view out ((output w d).eval v) (w.eval v)=encode (w.eval v) (value (w.eval v) (b.eval v) A D):=by
  have result:=computed b w num den d v m A D positive height wide af df ab db
  obtain ⟨t,o,within,odd_,eq_,all_⟩:=result.2
  refine ⟨result.1,?_⟩
  rw [eq_,value_factor (w.eval v) (b.eval v) t o A odd_ within]
  exact all_

end Paper7.NativeRationalLocalProgram
#print axioms Paper7.NativeRationalLocalProgram.localized_rational
#print axioms Paper7.NativeRationalLocalProgram.canonical
