import Paper7.NativeRationalSourceCorrectness
import Paper7.NativeRationalOutputFile

noncomputable section
namespace Paper7.NativeRational
open TruncatedProbeMenu NativeCauchy NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem original_postprocessor:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun N=>C*(N+1)^e) ∧
      ∀B H:ℕ,∀I:ℤ,∀x:Base,∀Z:ℚ,
        Z.num.natAbs≤2^B → Z.den≤2^B →
        rationalMap x=((2^H:ℕ):ℚ)*Z →
        (I:ZMod (2^NativeRationalOutputFile.precision B H))=reduce (NativeRationalOutputFile.precision B H) x →
        let P:=NativeRationalOutputFile.precision B H
        let R:=(I:ZMod (2^P)).val
        ∃z:ℤ×ℕ,
          Fields.bits (f (NativeRationalOutputFile.source B H R))=
            NativeRationalRescale.result (wordWidth P) H z ∧
          0<z.2*2^H ∧ (z.1:ℚ)/(z.2*2^H:ℕ)=Z:=by
  obtain ⟨D,o,f,C,e,run_,out⟩:=NativeRationalOutputFile.ordinary
  refine ⟨D,o,f,C,e,run_,?_⟩
  intro B H I x Z nb db image residue
  let P:=NativeRationalOutputFile.precision B H
  let R:=(I:ZMod (2^P)).val
  let q:=((2^H:ℕ):ℚ)*Z
  have valid:Valid (2^(B+H)) (2^P) R q.num q.den:=
    scaled_residue_valid B H P R x Z nb db image (by rw [ZMod.natCast_zmod_val];exact residue)
  have answer:=NativeRationalOutputFile.original_value B H R q.num q.den valid
  have fraction:((q.num:ℚ)/q.den)/(2^H:ℕ)=Z:=by
    rw [Rat.num_div_den]
    dsimp only [q]
    exact mul_div_cancel_left₀ Z (by exact_mod_cast (Nat.two_pow_pos H).ne')
  exact ⟨NativeRationalOutputFile.selected B H R,
    out B H R (ZMod.val_lt _).le,answer.1,answer.2.trans fraction⟩

end Paper7.NativeRational
#print axioms Paper7.NativeRational.original_postprocessor
