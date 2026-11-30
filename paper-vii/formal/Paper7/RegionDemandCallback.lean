import Paper7.RegionDeploymentLookupStep
import Paper7.NativeDfsFiniteDispatch
import Paper7.NativeDfsLeafProductLoop
/-! Suspend the actual ground program on a successor request, call the
addressed regional solver and deliver its entire signed return to the saved
continuation. A finishing ground step leaves the successor machine idle. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Move where
  U:ℕ
  origin:Word
  cur:Word
  op:Message U
  reply:Word

def Move.input (m:Move):Word:=false::pair m.origin m.cur
def Move.packet (m:Move):Word:=pair m.op.wire m.input
def Move.marked (m:Move):Word:=m.op.finish::m.packet
def Move.request (m:Move):Word:=pair m.origin (pair (tally m.op.key.vertex) m.op.key.ports)
def Move.resumed (m:Move):Word:=false::pair m.origin (continued m.op.value m.reply)
def Move.done_ (m:Move):Word:=true::m.op.value
def Move.result (m:Move):Word:=if m.op.finish then m.done_ else m.resumed
def Move.extent (m:Move):ℕ:=m.input.length+m.op.wire.length+m.reply.length+1

namespace Move

theorem data:Prints input (fun m=>pair m.origin m.cur):=dropOne (fun _:Move=>false) _
theorem requests:Prints packet request:=(copy packet).second.then_ data.first |>.both (copy packet).first.second.second

theorem tagging:Prints packet marked:=by
  let read_:=copy packet;have status:Prints packet (fun m=>stopWord m.op.finish):=read_.first.first
  have bit:=status.ifEmpty (constant packet [false]) (constant packet [true])
  apply (bit.append read_).congr;intro m;unfold marked;cases h:m.op.finish <;>rfl

theorem after_:Prints (fun m=>pair m.reply m.packet) resumed:=by
  let rd:=copy (fun m:Move=>pair m.reply m.packet)
  have orig:=rd.second.second.then_ data.first;have s:=rd.second.first.second.first
  exact (orig.both ((s.both rd.first).tag true)).tag false

theorem done_file:Prints packet done_:=(copy packet).first.second.first.tag true

theorem routine (D:Decider) (d:Fin D.k) (V:Decider) (v:Fin V.k):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,
    ∀(m:Move) (t w s r:ℕ),FileCall.Returns D d (Fields.word m.cur) (Fields.word m.op.wire) t w→
    (m.op.finish=false→FileCall.Returns V v (Fields.word m.request) (Fields.word m.reply) s r)→
    let P:=A*(m.extent+1)^e
    ∃u≤P+t+s,FileCall.Returns Z o (Fields.word m.input) (Fields.word m.result) u (P+max w r):=by
  obtain ⟨F,f,B,b,first⟩:=callback data.second tagging D d
  obtain ⟨G,g,K,k,child⟩:=callback requests after_ V v
  obtain ⟨Y,y,L,l,stop⟩:=done_file.returns
  let call_:Routine:=⟨G,g⟩;let done_:Routine:=⟨Y,y⟩
  obtain ⟨select,H,h,pick⟩:=Routines.marked call_ done_
  let packetSize:=fun n:ℕ=>3*(n+1)
  let head:=fun n:ℕ=>B*(n+1)^b
  let mid:=fun n:ℕ=>H*(packetSize n+1)^h
  let tail:=fun n:ℕ=>K*(packetSize n+n+1)^k+L*(packetSize n+1)^l
  have poly:PolyBound (fun n=>head n+1+mid n+tail n):=by
    dsimp only [head,mid,tail,packetSize]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly
  refine ⟨call F f select.device,Preparation.slot f select.out,A,e,?_⟩;intro m t w s r internal external
  let N:=m.extent;let P:=A*(N+1)^e
  let start:=B*(m.input.length+m.op.wire.length+1)^b
  let dispatch:=H*(m.packet.length+1)^h
  have n:N=m.input.length+m.op.wire.length+m.reply.length+1:=rfl
  have packetLength:m.packet.length≤packetSize N:=by rw [Move.packet,Product.pair_size];change _≤3*(N+1);omega
  have init:start≤head N:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) b)
  have mp:dispatch≤mid N:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (by omega) _)
  have cap:head N+1+mid N+tail N≤P:=pay N
  obtain ⟨u,hu,left⟩:=first m t w internal
  have act:∃z≤tail N+s,(if m.op.finish then done_ else call_).takes m.packet m.result z (tail N+r):=by
    cases flag:m.op.finish with
    | false=>
      obtain ⟨z,hz,ret⟩:=child m s r (external flag)
      have price:K*(m.packet.length+m.reply.length+1)^k≤tail N:=by
        apply (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega:m.packet.length+m.reply.length+1≤packetSize N+N+1) k)).trans (Nat.le_add_right ..)
      simp only [flag,Move.result,Bool.false_eq_true,if_false];exact ⟨z,hz.trans (Nat.add_le_add_right price _),space_mono ret (Nat.add_le_add_right price _)⟩
    | true=>
      obtain ⟨z,hz,ret⟩:=stop m
      have price:L*(m.packet.length+1)^l≤tail N:=(Nat.mul_le_mul_left L (Nat.pow_le_pow_left (Nat.add_le_add_right packetLength 1) l)).trans (Nat.le_add_left ..)
      simp only [flag,Move.result,if_true];exact ⟨z,(hz.trans price).trans (Nat.le_add_right ..),space_mono ret ((hz.trans price).trans (Nat.le_add_right ..))⟩
  obtain ⟨z,hz,midway⟩:=act;obtain ⟨a,ha,chosen⟩:=pick m.op.finish m.packet m.result z (tail N+r) midway
  have full:=FileCall.executed F f select.device select.out _ _ _ _ _ _ _ left chosen
  obtain ⟨q,hq,ret⟩:=full
  change a≤dispatch+z at ha;change u≤start+t at hu
  refine ⟨q,show q≤P+t+s by omega,space_mono ret ?_⟩
  change max (start+w) (dispatch+(tail N+r))≤P+max w r;omega

end Move
end Paper7.RegionHierarchy.Deployment.Demand
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Move.routine
