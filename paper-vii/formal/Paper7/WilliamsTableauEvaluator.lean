import Paper7.WilliamsTableauAddress
import Paper7.NormalBarrierTracePhysicalPredicate
import Paper7.MainUniformClauseFile
import Paper7.CircuitBlocksDeployedReversal

/-! On an arbitrary guessed file the fixed checker still returns one Boolean.
Consequently all addressed reads, including those made from malformed guesses,
belong to a single total function. Canonical guesses evaluate the exact C1 DAG. -/
noncomputable section
namespace Paper7.WilliamsTableau.Evaluator
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape ReductionLanguages CircuitEncoding
def result_ (w:Word):Bool:=FamilyDecision.answer (ExplicitFile.verifierProgram true) (Fields.word w)
def value (c y:Word):Bool:=result_ (Files.pair c y)
theorem run_:Prints (id:Word→Word) (fun z=>[result_ z]):=by
  let D:=ExplicitFile.checker true
  let verdict:=FamilyDecision.answer (ExplicitFile.verifierProgram true)
  obtain ⟨A,e,go⟩:=ExplicitFile.clock true
  refine ⟨DecisionOutput.device D,DecisionOutput.destination D,fun x=>Fields.word [verdict x],A+3,e,?_,fun _=>rfl⟩
  intro x;obtain ⟨t,lt,halt,h⟩:=go x;obtain ⟨u,lu,st,home,ret⟩:=DecisionOutput.printed D x t halt
  have eq:(run D.machine (D.initial x) t).register D.accept=verdict x:=Bool.eq_iff_iff.mpr h
  rw [eq] at ret
  have pos:0<(x.1+1)^e:=by positivity
  refine ⟨u,?_,st,home,ret⟩;change u≤(A+3)*(x.1+1)^e;change t≤A*(x.1+1)^e at lt
  rw [Nat.add_mul];omega
theorem apply_ {α:Type} {s c y:α→Word} (left:Computes s c) (right:Computes s y):
    Computes s (fun x=>[value (c x) (y x)]):=
  (left.both right).then_ (run_.computes.reindex (fun x=>Files.pair (c x) (y x)))
theorem correct (C:Circuit (Fin w)) (y:Fin w→Bool):value (ExplicitFile.word C) (List.ofFn y)=C.eval y:=by
  let x:=ReductionLanguages.pair (Fields.word (ExplicitFile.word C)) y
  have inp:Fields.word (Files.pair (ExplicitFile.word C) (List.ofFn y))=x:=by
    rw [←Fields.word_bits x,ShortWitness.original_pair,Fields.bits_word]
  unfold value result_;rw [inp]
  exact Bool.eq_iff_iff.mpr ((ExplicitFile.observed true x).symm.trans (ExplicitFile.exact C y))
def tape (f:Word) (p:WilliamsHierarchy.Program) (h d:ℕ):Wire p h d:=fun y=>value f (List.ofFn y)
theorem listed (p:WilliamsHierarchy.Program) (h d:ℕ) (C:Circuit (Fin (addrWidth p h d))):
    tape (ExplicitFile.word C) p h d=C.eval:=funext (correct C)
end Paper7.WilliamsTableau.Evaluator
#print axioms Paper7.WilliamsTableau.Evaluator.apply_
#print axioms Paper7.WilliamsTableau.Evaluator.listed
