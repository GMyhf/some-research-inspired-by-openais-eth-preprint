import Paper7.QuadraticVerifierPhysicalGateRaw
import Paper7.QuadraticVerifierPhysicalGateCounting
import Paper7.QuadraticVerifierSelectedPolicy

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation Relay

def AcceptanceCounted (P : OutputMachine) (F : Family 2) (o : Output):Prop:=
  ∃K e : ℕ,∀{w g : ℕ}(s : Source w g),SelectedCount.Quadratic s.program s.output s.cut →
    let ds:=residual s.reduction;let W:=K*(s.budget+1)^e
    ∃t,t≤2^s.rank*W ∧
      Loader.Answer (Chain.machine F P.device.machine P.out) (Chain.boot F P.out (P.device.initial (Fields.word s.spelling)))
        (Chain.output F P.device.k) 0 t W (o.address ds.1 ds.2.length) (o.length ds.1 ds.2.length) (o.bits ds.1 ds.2.length s.accepting)

theorem accept_of_raw (P : OutputMachine) (F : Family 2) (o : Output) (work : RawCounted P F o):
    AcceptanceCounted P F o:=by
  obtain ⟨K,e,h⟩:=work;refine ⟨K,e,?_⟩;intro w g s promise
  have result:=h s;rw [original_count s promise] at result;exact result

theorem source_c2 : AcceptanceCounted sourceRig Walsh.Exported.routine Walsh.Exported.spec:=
  accept_of_raw _ _ _ (count_raw _ raw_source _ _ Walsh.Exported.solves)

theorem policy_c2 :
    ∃K e : ℕ,∀{w g : ℕ}(p : SharedCircuit.Program (TruthCNF.Gate (Fin w)) g)(o : Fin g),
      let s:Source w g:=⟨p,o,SelectedPolicy.cut p⟩
      let ds:=residual s.reduction;let W:=K*(s.budget+1)^e;let F:=Walsh.Exported.routine;let P:=sourceRig
      ∃t,t≤2^s.rank*W ∧ Loader.Answer (Chain.machine F P.device.machine P.out)
        (Chain.boot F P.out (P.device.initial (Fields.word s.spelling))) (Chain.output F P.device.k) 0 t W 1
        ((ds.1+1)+1+(ds.1+1)) (Walsh.Exported.word (BitStream.low (ds.1+1) s.accepting [])):=by
  obtain ⟨K,e,h⟩:=source_c2
  exact ⟨K,e,fun p o=>h ⟨p,o,SelectedPolicy.cut p⟩ (SelectedPolicy.quadratic p o)⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.source_c2
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.policy_c2

