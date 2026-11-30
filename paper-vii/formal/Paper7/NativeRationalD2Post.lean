import Paper7.NativeRationalD2Values

/-! The rational reconstructor consumes the full signed CRT result of the
actual integer D2 call. Working widths and scale exponents are recovered
from the original source, not from mathematical values of the result. -/
noncomputable section
namespace Paper7.NativeRationalD2
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Problem.returned (p:Problem):Files.Word:=pair (NativeCRTIntegerFile.file p.x.budget p.I) p.x.source

theorem signed_input (I:ℤ) (B:ℕ):NativeCRTIntegerFile.file B I=NativeRationalIntegerFile.rawFile
    (NativeIntegerCRT.width B) I:=by
  cases I <;>rfl

theorem postprocessor:Prints Problem.returned Problem.output:=by
  let old:Prints Problem.returned (fun p=>p.x.source):=(copy Problem.returned).second
  let v:=fun p:Problem=>NativeRationalIntegerFile.params p.x.B p.x.H (NativeIntegerCRT.width p.x.budget)
  have pars (i:Fin 3):Prints Problem.returned (fun p=>tally (v p i)):=by
    fin_cases i
    · exact old.then_ ((env_field 3).reindex Problem.x)
    · exact old.then_ ((env_field 4).reindex Problem.x)
    · exact old.then_ (dimensions.2.2.reindex Problem.x)
  have raw:Prints Problem.returned (fun p=>NativeRationalIntegerFile.rawFile (NativeIntegerCRT.width p.x.budget) p.I):=
    (copy Problem.returned).first.congr (fun p=>signed_input p.I p.x.budget)
  have req:=frame Problem.returned (by decide:3≤252) v _ pars raw
  obtain ⟨D,o,f,A,e,clk,read_⟩:=NativeRationalIntegerFile.ordinary
  apply req.raw clk;intro p
  exact read_ p.x.B p.x.H _ p.I ((answer_small p).trans_le (Nat.pow_le_pow_right (by decide) (NativeAlgebraD2.crt_room _)))

end Paper7.NativeRationalD2
#print axioms Paper7.NativeRationalD2.postprocessor
