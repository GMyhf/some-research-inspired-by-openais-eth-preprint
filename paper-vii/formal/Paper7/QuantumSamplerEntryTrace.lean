import Paper7.QuantumSamplerStartPacket
import Paper7.QuantumPhysicalBorn

/-! The source tape contains only a framing tag, the basis input, and
the chronological gate records. The finite local machine starts with
the physical input head at zero and every work tape blank. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumFairPhysical QuantumCircuit QuantumOutputs QuantumSampler QuantumOneWay
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape
open CircuitLanguages.Preparation.Scratch.Map
def originalSource (z:CircuitInput):=Controller.source false (true::false::z.file)
def originalState (D:Decider) (o:Fin D.k) (z:CircuitInput):PhysicalState D o:=
  embed Hook ((Controller.device D o).initial (Fields.word (originalSource z))) 0

theorem record_format:Prints CircuitInput.file originalSource:=by
  let tag:=(((copy CircuitInput.file).tag false).tag true).tag false
  let paired:=tag.then_ (substitute (fun z:CircuitInput=>false::true::false::z.file) (fun b=>[true,b]))
  exact paired.append (constant CircuitInput.file [false])

theorem entry (D:Decider) (o:Fin D.k) (z:CircuitInput) (w:ℕ→Bool):
    ∃v≤2,trace (fair D o) w (originalState D o z) v=ready D o (fun _=>false) false (true::false::z.file) 0:=by
  let x:=true::false::z.file;let f:=Controller.source false x
  obtain ⟨u,hu,_,arrive⟩:=Controller.travel D o (fun _=>false) start f [] f false 2 (checked false x)
  obtain ⟨v,hv,hit,_⟩:=approach (Controller.table D o) (leave (slot D.k 0))
    (hook (slot D.k 0) (control D o (fun _=>false) issue)) _ _ u 0 w arrive
  refine ⟨v,hv.trans hu,?_⟩
  rw [originalState,Controller.boot,←resident D o (fun _=>false) false x 0];exact hit

def Initializes (D:Decider) (o:Fin D.k):Prop:=∀z:CircuitInput,∃t W,
  FileCall.Returns D o (Fields.word (Envelope.first z).raw) (Fields.word (initFrame z).file) t W

theorem entered (D:Decider) (o:Fin D.k) (init:Initializes D o) (z:CircuitInput):Started D o (originalState D o z) z:=by
  intro w
  obtain ⟨u,_,arr⟩:=entry D o z w
  obtain ⟨t,W,ret⟩:=init z
  obtain ⟨v,_,c,_,hit⟩:=QuantumFairPhysical.callback D o (fun _=>false) 0 w (true::false::z.file)
    (Packet.fresh_ (initFrame z)).body false t W ret
  exact ⟨u+v,c,by rw [split,arr];exact hit⟩

theorem complete_controller (D:Decider) (d:Fin D.k)
    (marginal:∀i:QuantumKernelRequest.Source,∃t W,
      FileCall.Returns D d (Fields.word i.source) (Fields.word (QuantumPrimeRoot.answerFile true i)) t W):
    ∃Z:Decider,∃o:Fin Z.k,FullyRuns Z o ∧ Initializes Z o:=by
  obtain ⟨P,p,A,a,runs⟩:=ordinary D d
  obtain ⟨Z,o,B,b,starts⟩:=accept_start P p
  refine ⟨Z,o,?_,?_⟩
  · intro u
    have ex:∃t W,u.calls D d t W:=by
      cases u with
      | coin z=>exact ⟨0,0,trivial⟩
      | fresh_ f=>
        by_cases h:f.pre.length<f.i.n
        · obtain ⟨t,W,run_⟩:=marginal (f.node h).child.request
          exact ⟨t,W,fun _=>run_⟩
        · exact ⟨0,0,fun k=>False.elim (h k)⟩
    obtain ⟨t,W,call_⟩:=ex
    obtain ⟨v,_,ran⟩:=runs u t W call_
    obtain ⟨j,_,ret⟩:=starts (.later u) v _ ran
    exact ⟨j,_,ret⟩
  · intro z;obtain ⟨v,_,ret⟩:=starts (.first z) 0 0 trivial;exact ⟨v,_,ret⟩
#print axioms entered
#print axioms complete_controller
end Paper7.QuantumSamplingBranch
end
