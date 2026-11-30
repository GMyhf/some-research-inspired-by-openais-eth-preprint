import Paper7.NativeDfsFileCallback
/-! Feed a polynomially printed request to an unrestricted ordinary
callee, preserving both genuine time and its separate space bound. -/
namespace Paper7.NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem forward {α:Type u} {a b:α→Word} (pr:Prints a b) (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀i (y:Input) (t W:ℕ),FileCall.Returns D d (Fields.word (b i)) y t W →
    let P:=C*((a i).length+1)^e
    ∃u≤P+1+t,FileCall.Returns Z o (Fields.word (a i)) y u (max P W):=by
  obtain ⟨A,k,C,e,run_⟩:=pr.returns;refine ⟨call A k D,Preparation.slot k d,C,e,?_⟩;intro i y t W target
  obtain ⟨p,hp,sent⟩:=run_ i
  obtain ⟨u,hu,done_⟩:=FileCall.executed A k D d _ _ _ p t p W sent target
  exact ⟨u,by omega,space_mono done_ (by omega)⟩
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.forward
