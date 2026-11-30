import Paper7.NativeDfsRawFiles

/-! Keep actual structured files opaque while transporting their
ordinary interpreter to Boolean-word file interfaces. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem from_raw {α:Type u} (src dst:α→Input) {D:Decider} {o:Fin D.k} {F:Input→Input} {A e:ℕ}
    (clock:PrintsWithin D o F (fun n=>A*(n+1)^e)) (value:∀a,F (src a)=dst a):
    Prints (fun a=>Fields.bits (src a)) (fun a=>Fields.bits (dst a)):=by
  refine ⟨D,o,F,A,e,clock,?_⟩
  intro a
  exact (congrArg F (Fields.word_bits (src a))).trans ((value a).trans (Fields.word_bits (dst a)).symm)

end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.from_raw
