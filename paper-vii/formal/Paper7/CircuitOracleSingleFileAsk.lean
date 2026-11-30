import Paper7.CircuitOraclePhysicalCall
import Paper7.CircuitOracleCountCopy
import Paper7.CircuitLanguageFamilyFileTransducer
import Paper7.CircuitOracleRelativeClasses

/-! The common two-track oracle consumes the actual emitted file, including
the empty word. Its input is copied to the dedicated query port. -/
namespace Paper7.CircuitLanguages.Relativized.FileAsk
open WordSimulation.MultiTape Counter Preparation ReductionLanguages

def submit:= (CountBank.transfer some).ask

theorem asked (A : Word→Bool) (x : Input):∃t≤2*x.1+4,let z:=submit.execute A 0 (submit.initial x) t
    submit.command z=.halt ∧ submit.readout z=A (Fields.bits x):=by
  have path:=CountBank.copy_run x A (fun _=>0) [] rfl some
  obtain ⟨t,ht,stop,answer⟩:=ask_run path
  exact ⟨t,by omega,stop,by simpa only [List.filterMap_some,List.nil_append] using answer⟩

def device (F : CounterCode.Stmt.Emitter.Family 1) (s : FamilyFile.Selection 1):=
  Handoff.call (FamilyFile.transducer F s) (FamilyFile.output F s) submit

theorem complete (F : CounterCode.Stmt.Emitter.Family 1) (s : FamilyFile.Selection 1):
    ∃C d,∀(A : Word→Bool) (x : Input),let y:=FamilyFile.original F s x;let M:=device F s
      ∃t≤C*(x.1+1)^d+1+(2*y.length+4),let Z:=M.execute A 0 (M.initial x) t
      M.command Z=.halt ∧ M.readout Z=A y:=by
  obtain ⟨C,d,copied⟩:=FamilyFile.files F s
  refine ⟨C,d,?_⟩;intro A x
  let y:=Fields.word (FamilyFile.original F s x)
  obtain ⟨u,hu,gone,home,file⟩:=copied x
  obtain ⟨v,hv,stop,ans⟩:=asked A y
  obtain ⟨t,ht,done,answer⟩:=Handoff.called _ _ submit A x y u v gone home file stop
  rw [show Fields.bits y=FamilyFile.original F s x from Fields.bits_word _] at ans
  exact ⟨t,ht.trans (Nat.add_le_add (Nat.add_le_add_right hu 1) hv),done,answer.trans ans⟩

theorem guarded (F : CounterCode.Stmt.Emitter.Family 1) (s : FamilyFile.Selection 1) (a b : ℕ)
    (size:∀x,(FamilyFile.original F s x).length≤a*(x.1+1)^b) (A : Word→Bool):
    ∃V : Complexity.Verifier A,∀x,Complexity.Accept A V.device x↔A (FamilyFile.original F s x)=true:=by
  obtain ⟨C,d,program⟩:=complete F s
  have p:PolyBound (fun n=>C*(n+1)^d+1+(2*(a*(n+1)^b)+4)):=
    (((PolyBound.constant C).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow d)).add (PolyBound.constant 1)).add
      (((PolyBound.constant 2).mul ((PolyBound.constant a).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow b))).add (PolyBound.constant 4))
  obtain ⟨K,D,price⟩:=p
  let M:=device F s
  have halts:Complexity.Halts A M (fun n=>K*(n+1)^D):=by
    intro x;obtain ⟨t,ht,stop,_⟩:=program A x
    have h:=size x
    exact ⟨t,le_trans (le_trans ht (show C*(x.1+1)^d+1+(2*(FamilyFile.original F s x).length+4)≤C*(x.1+1)^d+1+(2*(a*(x.1+1)^b)+4) by omega)) (price x.1),stop⟩
  refine ⟨⟨_,_,M,K,D,halts⟩,?_⟩
  intro x;obtain ⟨t,_,stop,answer⟩:=program A x
  exact (Complexity.observed x t stop).symm.trans (Iff.of_eq (congrArg (fun b : Bool=>b=true) answer))

end Paper7.CircuitLanguages.Relativized.FileAsk
#print axioms Paper7.CircuitLanguages.Relativized.FileAsk.guarded

