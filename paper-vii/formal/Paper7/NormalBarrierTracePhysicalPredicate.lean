import Paper7.NormalBarrierTracePhysicalPointFile
import Paper7.CircuitLanguageExplicitVerifier
import Paper7.CircuitLanguageDecisionOutput
import Paper7.NativeDfsFileOperations

/-! An actual original Boolean circuit is evaluated on the complete vector
emitted by the modular trace program. A fixed ordinary machine returns
the circuit's single output bit on a separate occupied tape at the origin. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Predicate
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CircuitEncoding
structure Evaluation where
  w:ℕ
  C:Circuit (Fin w)
  y:Fin w→Bool
def evaluationSource (a:Evaluation):Word:=Files.pair (ExplicitFile.word a.C) (List.ofFn a.y)
theorem original:Prints evaluationSource (fun a=>[a.C.eval a.y]):=by
  let D:=ExplicitFile.checker true
  let verdict:=fun x=>FamilyDecision.answer (ExplicitFile.verifierProgram true) x
  obtain ⟨A,e,go⟩:=ExplicitFile.clock true
  refine ⟨DecisionOutput.device D,DecisionOutput.destination D,fun x=>Fields.word [verdict x],A+3,e,?_,?_⟩
  · intro x
    obtain ⟨t,lt,halt,h⟩:=go x
    obtain ⟨u,lu,st,home,ret⟩:=DecisionOutput.printed D x t halt
    have eq:(run D.machine (D.initial x) t).register D.accept=verdict x:=Bool.eq_iff_iff.mpr h
    rw [eq] at ret
    have pos:0<(x.1+1)^e:=by positivity
    refine ⟨u,?_,st,home,ret⟩
    change u≤(A+3)*(x.1+1)^e
    change t≤A*(x.1+1)^e at lt
    rw [Nat.add_mul];omega
  · intro a
    let x:=ReductionLanguages.pair (Fields.word (ExplicitFile.word a.C)) a.y
    have initial:Fields.word (evaluationSource a)=x:=by
      rw [←Fields.word_bits x,ShortWitness.original_pair,Fields.bits_word];rfl
    rw [initial]
    have out:verdict x=a.C.eval a.y:=Bool.eq_iff_iff.mpr ((ExplicitFile.observed true x).symm.trans (ExplicitFile.exact a.C a.y))
    change Fields.word [verdict x]=Fields.word [a.C.eval a.y]
    rw [out]

structure Job where
  point:Probe.Job
  C:Circuit (Fin point.w)
def source (x:Job):Word:=Files.pair (ExplicitFile.word x.C) (Probe.source x.point)
def coordinates (x:Job):Fin x.point.w→Bool:=fun i=>bitAt x.point.modulus x.point.argument x.point.parameter i.val
theorem file:Prints source (fun x=>[x.C.eval (coordinates x)]):=by
  let left:=fun x:Job=>ExplicitFile.word x.C;let right:=fun x:Job=>Probe.source x.point
  have both:Prints source (fun x=>Files.pair (left x) (List.ofFn (coordinates x))):=
    (fst_ left right).both ((snd_ left right).then_ (Probe.printed.reindex Job.point))
  exact both.then_ (original.reindex (fun x:Job=>(⟨x.point.w,x.C,coordinates x⟩:Evaluation)))
end Paper7.NormalBarrier.BinaryModulus.Physical.Predicate
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Predicate.original
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Predicate.file

