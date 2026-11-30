import Paper7.QuantumSamplerBranchFile
import Paper7.QuantumPrimeAnswerWords

/-! Prepare the only contracted marginal at a node from the unmodified
circuit and the actual prefix. Both request and reply include the same
original bits. A return is converted to the physical cached mass. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open NativeDfsControl.Files QuantumMassStage QuantumKernelRequest QuantumGates QuantumFrontier QuantumCircuit QuantumSurd QuantumDyadic
structure Node where
  i:Source
  pre:List Bool
  short:pre.length < i.n
def Node.parent (z:Node):=nums (QuantumTrialSource.budget z.i.gs+1) (QuantumOutputs.query z.i.gs z.i.x z.pre)
def Node.file (z:Node):=fresh (QuantumLocalArchive.raw z.i) z.pre z.parent
def Node.live (z:Node):Live:=⟨z.i,z.pre,z.short,[]⟩
def Node.child (z:Node):QuantumSamplingPrefix.Input:=
  ⟨z.i.n,z.i.gs,z.i.x,z.i.z,z.pre++[false],by have lt:=z.short;simp;omega⟩
def Node.replied (z:Node):=pair z.file (QuantumPrimeRoot.answerFile true z.child.request)
theorem node_payload:Prints Node.file (fun z=>pair (QuantumLocalArchive.raw z.i) (pair z.pre z.parent)):=
  (dropOne (fun _=>false) (fun z:Node=>false::false::pair (QuantumLocalArchive.raw z.i) (pair z.pre z.parent))).then_
    ((dropOne (fun _=>false) (fun z:Node=>false::pair (QuantumLocalArchive.raw z.i) (pair z.pre z.parent))).then_
      (dropOne (fun _=>false) (fun z:Node=>pair (QuantumLocalArchive.raw z.i) (pair z.pre z.parent))))
theorem child_request:Prints Node.file (fun z=>z.child.request.source):=by
  let base:=node_payload
  exact (base.first.both (base.second.first.append (constant Node.file [false]))).then_ (QuantumSamplingPrefix.original.reindex Node.child)
theorem child_value (z:Node):
    QuantumMarginal.two z.i.gs z.i.x z.child.request.z z.child.request.J=QuantumOutputs.query z.i.gs z.i.x (z.pre++[false]):=by
  have lt:=z.short;have ok:(z.pre++[false]).length≤z.i.n:=by simp;omega
  rw [QuantumOutputs.query,if_pos ok];rfl
theorem node_return:Prints Node.replied (fun z=>z.live.file):=by
  let ready:=copy Node.replied
  let base:=ready.first.then_ node_payload
  let child:=ready.first.then_ child_request
  let measured:=(child.both ready.second).then_ (QuantumPrimeRoot.cached.reindex (fun z:Node=>z.child.request))
  have mass:Prints Node.replied (fun z=>nums (QuantumTrialSource.budget z.i.gs+1) (QuantumOutputs.query z.i.gs z.i.x (z.pre++[false]))):=
    measured.congr (fun z=>congrArg (nums _) (child_value z))
  let cap:=base.first.then_ (QuantumMassStage.public_.1.reindex Node.i)
  let stage:=cap.both ((constant Node.replied []).both (base.second.second.both mass))
  exact base.first.both (base.second.first.both stage)
def nextCoin (v:Bool×Live):=received v.1 v.2
theorem coin_dynamical:Prints nextCoin (fun v=>(addCoin v.1 v.2).file):=by
  let rest:=dropOne (fun _=>false) (fun v:Bool×Live=>v.1::true::v.2.file)
  let split:=splitBits nextCoin (fun v=>v.1) (fun v=>true::v.2.file) rest
  let orig:=split.2.then_ (dropOne (fun _=>true) (fun v:Bool×Live=>v.2.file))
  let stage:=orig.second.second
  let updatedStage:=stage.first.both ((stage.second.first.append split.1).both stage.second.second)
  exact orig.first.both (orig.second.first.both updatedStage)
theorem on_reply:Prints Node.replied (fun z=>result (decision z.live) z.live):=
  node_return.then_ (transition.reindex Node.live)
theorem on_coin:Prints nextCoin (fun v=>result (decision (addCoin v.1 v.2)) (addCoin v.1 v.2)):=
  coin_dynamical.then_ (transition.reindex (fun v:Bool×Live=>addCoin v.1 v.2))
#print axioms child_request
#print axioms on_reply
#print axioms on_coin
end Paper7.QuantumSamplingBranch
end
