import Paper7.NativeRationalIntegerFile
import Paper7.NativeRationalOriginalLocal

noncomputable section
namespace Paper7.NativeRational
open TruncatedProbeMenu NativeCauchy NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem full_integer_postprocessor:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun N=>C*(N+1)^e) ∧
      ∀B H n:ℕ,∀I:ℤ,∀x:Base,∀Z:ℚ,
        I.natAbs<2^n → Z.num.natAbs≤2^B → Z.den≤2^B →
        rationalMap x=((2^H:ℕ):ℚ)*Z →
        (I:ZMod (2^NativeRationalOutputFile.precision B H))=reduce (NativeRationalOutputFile.precision B H) x →
        ∃z:ℤ×ℕ,
          Fields.bits (f (NativeRationalIntegerFile.source B H n I))=
            NativeRationalRescale.result (wordWidth (NativeRationalOutputFile.precision B H)) H z ∧
          0<z.2*2^H ∧ (z.1:ℚ)/(z.2*2^H:ℕ)=Z:=by
  obtain ⟨D,o,f,C,e,run_,out⟩:=NativeRationalIntegerFile.ordinary
  refine ⟨D,o,f,C,e,run_,?_⟩
  intro B H n I x Z small nb db image mod_
  let P:=NativeRationalOutputFile.precision B H
  let R:=NativeRationalIntegerFile.residue B H I
  let q:=((2^H:ℕ):ℚ)*Z
  have valid:Valid (2^(B+H)) (2^P) R q.num q.den:=
    scaled_residue_valid B H P R x Z nb db image (by change ((I:ZMod (2^P)).val:ZMod (2^P))=_;rw [ZMod.natCast_zmod_val];exact mod_)
  have answer:=NativeRationalOutputFile.original_value B H R q.num q.den valid
  have fraction:((q.num:ℚ)/q.den)/(2^H:ℕ)=Z:=by
    rw [Rat.num_div_den]
    dsimp only [q]
    exact mul_div_cancel_left₀ Z (by exact_mod_cast (Nat.two_pow_pos H).ne')
  exact ⟨NativeRationalOutputFile.selected B H R,out B H n I small,answer.1,answer.2.trans fraction⟩

theorem full_original_postprocessor:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun N=>C*(N+1)^e) ∧
      ∀M v B:ℕ,∀b:Fin v→ℕ,∀q:Fin v→(Fin M→Bool)→ℚ,
        (∀i σ,(q i σ).den≤2^(b i))→
        (rationalContraction q).num.natAbs≤2^B→(rationalContraction q).den≤2^B→
        let H:=∑i,b i
        let P:=NativeRationalOutputFile.precision B H
        let I:=NativeIntegerMonomial.contraction (fun i σ=>originalInteger P (b i) (q i σ))
        ∃z:ℤ×ℕ,
          Fields.bits (f (NativeRationalIntegerFile.source B H (M+v*P+1) I))=
            NativeRationalRescale.result (wordWidth P) H z ∧
          0<z.2*2^H ∧ (z.1:ℚ)/(z.2*2^H:ℕ)=rationalContraction q:=by
  obtain ⟨D,o,f,C,e,run_,out⟩:=full_integer_postprocessor
  refine ⟨D,o,f,C,e,run_,?_⟩
  intro M v B b q height nb db
  let H:=∑i,b i
  let P:=NativeRationalOutputFile.precision B H
  let I:=NativeIntegerMonomial.contraction (fun i σ=>originalInteger P (b i) (q i σ))
  have small:I.natAbs<2^(M+v*P+1):=
    (original_temporary_height P b q).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  apply out B H (M+v*P+1) I (localizedContraction (fun i σ=>originalLocal (b i) (q i σ)))
    (rationalContraction q) small nb db
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using original_scaled_contraction b q height
  · exact original_contraction_residue P b q height

end Paper7.NativeRational
#print axioms Paper7.NativeRational.full_integer_postprocessor
#print axioms Paper7.NativeRational.full_original_postprocessor
