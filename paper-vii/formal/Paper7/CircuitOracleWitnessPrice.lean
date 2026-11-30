import Paper7.CircuitOracleCompactCountFull

/-! The physical full-width results are measured on the original binary
file even when its declared number of primaries exceeds that length. -/
namespace Paper7.CircuitLanguages.Relativized.WitnessPrice
open Gates Probes ReductionLanguages Counter CompactWords

def scale (a : Exponent) (s w : ℕ):=(s+1)*(2^(a.ticks w))^(a.denominator+1)
theorem width (a : Exponent) (w : ℕ):w≤(2^(a.ticks w))^a.denominator:=by
  have minimum: w^a.numerator≤(a.ticks w)^a.denominator:=by
    have v:=(Fields.minima (a.denominator-1) (w^a.numerator)).1
    simpa only [Exponent.ticks,Nat.sub_add_cancel (a.positive.trans a.proper)] using v
  have exp:w≤w^a.numerator:=by
    by_cases z:w=0
    · rw [z];exact Nat.zero_le _
    · simpa only [pow_one] using Nat.pow_le_pow_right (by omega:0<w) a.positive
  exact exp.trans (minimum.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=a.ticks w)).le _))

theorem bounds (a : Exponent) (s w : ℕ):s+1≤scale a s w ∧ w≤scale a s w ∧ 2^(a.ticks w)≤scale a s w:=by
  let E:=2^(a.ticks w)
  have h:0<E:=Nat.two_pow_pos _
  have p:0<E^(a.denominator+1):=pow_pos h _
  have first:s+1≤(s+1)*E^(a.denominator+1):=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (s+1) p
  have last_:E^(a.denominator+1)≤(s+1)*E^(a.denominator+1):=by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (E^(a.denominator+1)) (show 1≤s+1 by omega)
  exact ⟨first,(width a w).trans ((Nat.pow_le_pow_right h (Nat.le_succ _)).trans last_),
    (show E≤E^(a.denominator+1) from by simpa only [pow_one] using Nat.pow_le_pow_right h (show 1≤a.denominator+1 by omega)).trans last_⟩

theorem charged (a : Exponent) (C d s w : ℕ):
    C*(scale a s w+1)^d≤(C*2^d)*(s+1)^d*2^(((a.denominator+1)*d)*(a.ticks w)):=by
  let n:=scale a s w
  have h:0<n:=(Nat.succ_pos s).trans_le (bounds a s w).1
  have z:n+1≤2*n:=by omega
  have le:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left z d)
  apply le.trans_eq
  change C*(2*((s+1)*(2^(a.ticks w))^(a.denominator+1)))^d=_
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
  ac_rfl

theorem original_count (a : Exponent):∃K D F : ℕ,∀(r : Raw→Bool) {w : ℕ} (c : Circuit w),
    let x:=Fields.word (File.write c);let A:=(CircuitScheme.scheme a.ticks).oracle r;let M:=CompactCount.machine a
    ∃t≤K*(x.1+1)^D*2^(F*a.ticks w),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head (CompactCount.padded a)=0 ∧
      S.tape (CompactCount.padded a)=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field (w+1) (Nat.card (Coordinates.Accept c A)))):=by
  obtain ⟨k,d,count⟩:=CompactCount.full a
  let fee:=fun n : ℕ=>k*(n+n+1)^d*n
  have poly:PolyBound fee:=by
    unfold fee
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,D,cap⟩:=poly
  refine ⟨C*2^D,D,(a.denominator+1)*D,?_⟩;intro r w c
  let s:=(File.write c).length
  let n:=scale a s w
  obtain ⟨t,ht,stop,home,bytes,_⟩:=count r c
  obtain ⟨l,m,z⟩:=bounds a s w
  have first:s+w+1≤n+n+1:=by omega
  have paid:t≤fee n:=ht.trans (Nat.mul_le_mul (Nat.mul_le_mul_left k (Nat.pow_le_pow_left first d)) z)
  exact ⟨t,(paid.trans (cap n)).trans (charged a C D s w),stop,home,bytes⟩

end Paper7.CircuitLanguages.Relativized.WitnessPrice
#print axioms Paper7.CircuitLanguages.Relativized.WitnessPrice.original_count
