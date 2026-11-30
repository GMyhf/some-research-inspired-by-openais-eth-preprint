import Paper7.NativeRationalLocalization
import Paper7.NativeRationalScaledHeight
import Paper7.NativeIntegerContractionBound

noncomputable section
namespace Paper7.NativeRational
open TruncatedProbeMenu NativeCauchy
open scoped BigOperators

theorem scaled_residue_valid (B H P R:ℕ) (x:Base) (z:ℚ)
    (nb:z.num.natAbs≤2^B) (db:z.den≤2^B)
    (image:rationalMap x=((2^H:ℕ):ℚ)*z) (res:(R:ZMod (2^P))=reduce P x):
    let q:=((2^H:ℕ):ℚ)*z
    Valid (2^(B+H)) (2^P) R q.num q.den:=by
  have height:=scaled_height B H z nb db
  refine ⟨height.1,Rat.den_pos _,height.2,?_⟩
  have h:=residue_congruence P R x ((((2^H:ℕ):ℚ)*z).num) ((((2^H:ℕ):ℚ)*z).den)
    (Rat.den_pos _) (by rw [Rat.num_div_den];exact image) res
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem source_valid {V S:Type*} [Fintype V] [Fintype S]
    (B P:ℕ) (b:V→ℕ) (t:V→S→ℕ) (a d c:V→S→ℤ)
    (tb:∀v s,t v s≤b v) (odd_:∀v s,Odd (d v s))
    (local_:∀v s,(c v s:ZMod (2^P))=reduce P (localScaled (b v) (t v s) (a v s) (d v s)))
    (nb:(rationalContraction (fun v s=>(a v s:ℚ)/((2:ℚ)^(t v s)*(d v s:ℚ)))).num.natAbs≤2^B)
    (db:(rationalContraction (fun v s=>(a v s:ℚ)/((2:ℚ)^(t v s)*(d v s:ℚ)))).den≤2^B):
    let H:=∑v,b v
    let Z:=rationalContraction (fun v s=>(a v s:ℚ)/((2:ℚ)^(t v s)*(d v s:ℚ)))
    let R:=((∑s,∏v,c v s:ℤ):ZMod (2^P)).val
    let q:=((2^H:ℕ):ℚ)*Z
    Valid (2^(B+H)) (2^P) R q.num q.den:=by
  classical
  apply scaled_residue_valid B (∑v,b v) P _
    (localizedContraction (fun v s=>localScaled (b v) (t v s) (a v s) (d v s))) _ nb db
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using scaled_contraction b t a d tb odd_
  · rw [ZMod.natCast_zmod_val]
    exact integer_reduction P _ c local_

theorem temporary_integer_height (c:Fin v→(Fin M→Bool)→ℤ) (P:ℕ)
    (bound:∀i σ,(c i σ).natAbs≤2^P):
    (NativeIntegerMonomial.contraction c).natAbs≤2^(M+v*P):=by
  have h:=NativeIntegerMonomial.original_bound c (fun _=>P) bound
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h

end Paper7.NativeRational
#print axioms Paper7.NativeRational.source_valid
#print axioms Paper7.NativeRational.temporary_integer_height
