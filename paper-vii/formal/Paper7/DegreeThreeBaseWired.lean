import Paper7.DegreeThreeBaseRecover
import Paper7.DegreeThreeBaseSignals
import Paper7.DegreeThreeWiring

/-! The complete named base graph and its public variable/clause
signals, with the full two-sided tour parametrization. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Base
open Equiv
open scoped Classical
variable {n m:ℕ}

abbrev Label (n m:ℕ):=Fin n⊕(Fin m×Fin 3)
def signal:Label n m→Edge n m:=Sum.elim variableSignal (fun z=>clauseSignal z.1 z.2)

theorem direct_injective:Function.Injective directPosition:=by decide
theorem signal_injective:Function.Injective (@signal n m):=by
  rintro (v|⟨c,i⟩) (w|⟨d,j⟩) h
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj h))
  · have hs:=congrArg (graph n m).src h
    change variable_ v 0=(graph n m).src (clauseSignal d j) at hs
    rw [clause_signal_source] at hs
    cases hs
  · have hs:=congrArg (graph n m).src h
    change (graph n m).src (clauseSignal c i)=variable_ w 0 at hs
    rw [clause_signal_source] at hs
    cases hs
  · have hs:=congrArg (graph n m).src h
    change (graph n m).src (clauseSignal c i)=(graph n m).src (clauseSignal d j) at hs
    rw [clause_signal_source,clause_signal_source] at hs
    have same:=Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hs))
    exact congrArg Sum.inr (Prod.ext same.1 (direct_injective same.2))

def wired (n m:ℕ):Wired (Label n m) where
  V:=Vertex n m
  E:=Edge n m
  vertexType:=inferInstance
  edgeType:=inferInstance
  G:=graph n m
  signal:=⟨signal,signal_injective⟩

def tourEquiv:((Fin n→Bool)×(Fin m→Fin 3))≃(graph n m).Tour:=
  Equiv.ofBijective (fun z=>generate z.1 z.2)
    ⟨generate_injective,fun t=>⟨(recoveredAssignment t,recoveredChoice t),reconstructed t⟩⟩

theorem duplicates:(wired n m).Duplicates:=by
  intro e f hs hd
  rcases parallel_cases e f hs hd with eq|⟨v,side⟩
  · exact .inl eq
  · refine .inr ⟨Sum.inl v,?_⟩
    rcases side with ⟨_,hf⟩|⟨_,he⟩
    · exact .inr hf
    · exact .inl he

end Paper7.DegreeThreeHamiltonian.Base
#print axioms Paper7.DegreeThreeHamiltonian.Base.tourEquiv
#print axioms Paper7.DegreeThreeHamiltonian.Base.duplicates
