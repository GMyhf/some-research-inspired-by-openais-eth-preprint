import Paper7.QuantumPrimeWholeTime
import Paper7.CircuitBlocksD2OriginalRing

/-! An original local integer depends only on the exact signed graph
vertex and its ordered incident bits. This follows from the actual
integer printer and the injective signed binary return, including a
zero magnitude. No global assignment is supplied to the printer. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open QuantumKernelRequest QuantumKernelRadix QuantumKernelPrime
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open NativeDfsActive NativeDfsNetwork.BareGraph CircuitBlocks.Boundary.Monomial
def object (s:Bool) (i:Source):Data:=
  ⟨edges s i,lefts s i,rights s i,0,le s i,re s i,fun _=>false,fun _=>false⟩
def ports (s:Bool) (i:Source) (a:Fin (lefts s i+rights s i)) (σ:Fin (edges s i)→Bool):List Bool:=
  let t:Query s:=⟨i,a,σ⟩
  t.spins (!t.isLeft)
def scalarRead (xs:List Bool):ℤ:=NativeJetInteger.integer (xs.headD false) xs.tail

theorem same_integer (s:Bool) (i:Source) (a:Fin (lefts s i+rights s i)) (σ τ:Fin (edges s i)→Bool)
    (same:ports s i a σ=ports s i a τ):weights s i a σ=weights s i a τ:=by
  let x:Local s:=⟨⟨i,a,σ⟩,radix s i+1⟩
  let y:Local s:=⟨⟨i,a,τ⟩,radix s i+1⟩
  have eq_:x.file=y.file:=by
    change pair _ (pair _ (pair _ (ports s i a σ)))=pair _ (pair _ (pair _ (ports s i a τ)));rw [same];rfl
  obtain ⟨D,o,F,A,e,_,printed⟩:=returned s
  have f:=((printed x).symm.trans ((congrArg (fun v=>F (Fields.word v)) eq_).trans (printed y)))
  have z:=congrArg (fun v=>scalarRead (Fields.bits v)) f
  simp only [Fields.bits_word] at z
  have rd (u:Local s):scalarRead (NativeBivariateEvaluate.resultFile (k u) (scalar u))=scalar u:=
    integer _ _ (QuantumKernelRadix.small u)
  exact (rd x).symm.trans (z.trans (rd y))

def integerEntry (s:Bool) (i:Source) (a:Fin (lefts s i+rights s i)) (xs:List Bool):ℤ:=
  if h:∃σ,ports s i a σ=xs then weights s i a h.choose else 0

theorem actual_integer (s:Bool) (i:Source) (a:Fin (lefts s i+rights s i)) (σ:Fin (edges s i)→Bool):
    integerEntry s i a (ports s i a σ)=weights s i a σ:=by
  let h:∃τ,ports s i a τ=ports s i a σ:=⟨σ,rfl⟩
  rw [integerEntry,dif_pos h];exact same_integer s i a h.choose σ h.choose_spec

def parityTask (s:Bool) (j:Job):SourceGraph.Task:=⟨object s j.i,j.modulus,[]⟩
def problem (s:Bool) (j:Job):Direct.Problem:=⟨root s j,fun a bits=>SourceGraph.coefficient (edges s j.i+1) j.modulus (integerEntry s j.i a bits)⟩

theorem actual_ports (s:Bool) (j:Job) (a:Fin (lefts s j.i+rights s j.i)) (σ:Fin (edges s j.i)→Bool):
    (NativeDfsLeaf.OwnerFile.Query.mk (problem s j).geom σ a).ports=ports s j.i a σ:=rfl

set_option maxHeartbeats 600000 in
theorem actual_reply (s:Bool) (j:Job) (prime:j.modulus.Prime):
    (problem s j).answer=Batch.littleReply (weights s j.i) j.modulus:=by
  let z:=parityTask s j;let f:=integerEntry s j.i
  have val_:SourceGraph.value z.g f=weights s j.i:=by
    funext a σ
    rw [SourceGraph.actual_value z f]
    exact actual_integer s j.i a σ
  have original_:(problem s j).original=(SourceGraph.problem z f).original:=rfl
  have ans:(problem s j).answer=(SourceGraph.problem z f).answer:=by
    rw [Direct.Problem.original_answer,Direct.Problem.original_answer,original_];rfl
  exact ans.trans ((SourceGraph.whole_reply z f prime).trans (congrArg (fun c=>Batch.littleReply c j.modulus) val_))
#print axioms same_integer
#print axioms actual_reply
end Paper7.QuantumPrimeRoot
end
