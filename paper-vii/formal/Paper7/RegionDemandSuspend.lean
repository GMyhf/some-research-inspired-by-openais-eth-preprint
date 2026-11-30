import Paper7.RegionDemandCallback
import Paper7.NativeDfsStackSpace
/-! Ground execution as individual transitions of a flat physical stack.
The dispatcher runs the supplied program, emits a real descent for every
unfinished operation, and retains just its source and continuation. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Suspend
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open NativeDfsControl.Routines CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def fresh (q:Word):Word:=false::false::q
def ground (origin cur:Word):Word:=false::true::pair origin cur
def save (origin ctx:Word):Word:=false::pair origin ctx
def resumed (origin ctx answer:Word):Word:=StackFile.resume (save origin ctx) answer

def event (m:Move):Event:=
  if m.op.finish then .complete m.op.value else .descend (fresh m.request) (save m.origin m.op.value)
def source (m:Move):Word:=pair m.origin m.cur
def packet (m:Move):Word:=pair m.op.wire (source m)

theorem answer_file:Prints packet (fun m=>(event m).code):=by
  let rd:=copy packet
  have val_:Prints packet (fun m=>m.op.value):=rd.first.second.first
  have origin:Prints packet Move.origin:=rd.second.first
  have child:Prints packet (fun m=>fresh m.request):=((origin.both rd.first.second.second).tag false).tag false
  have keep:Prints packet (fun m=>save m.origin m.op.value):=(origin.both val_).tag false
  have push_:=((child.both keep).tag true).tag false
  have finish:=val_.tag true
  have flag:Prints packet (fun m=>stopWord m.op.finish):=rd.first.first
  apply (flag.ifEmpty push_ finish).congr;intro m
  cases eq:m.op.finish <;> simp only [stopWord,eq,event,if_true,if_false,Bool.false_eq_true,List.length_nil,List.length_cons,
    Nat.zero_add,Nat.one_ne_zero,Event.code]

theorem ground_machine (D:Decider) (d:Fin D.k):∃Z:Routine,∃A e:ℕ,∀(m:Move) (t W:ℕ),
    FileCall.Returns D d (Fields.word m.cur) (Fields.word m.op.wire) t W→let P:=A*((source m).length+m.op.wire.length+1)^e
    ∃u≤P+t,Z.takes (source m) (event m).code u (P+W):=by
  obtain ⟨Z,z,A,e,run_⟩:=callback (copy source).second answer_file D d
  exact ⟨⟨Z,z⟩,A,e,run_⟩

structure Return where
  origin:Word
  ctx:Word
  answer:Word

def Return.body (r:Return):Word:=pair (save r.origin r.ctx) r.answer
def Return.event (r:Return):Event:=.advance (ground r.origin (continued r.ctx r.answer))
theorem return_file:Prints Return.body (fun r=>r.event.code):=by
  let rd:=copy Return.body
  have s:Prints Return.body (fun r=>pair r.origin r.ctx):=rd.first.then_ (dropOne (fun _:Return=>false) _)
  have raw:=s.first.both ((s.second.both rd.second).tag true)
  exact (((raw.tag true).tag false).tag false).tag false

/-- The fresh-region phase is a routine on just a query file. Both the ground
and resume phases are built here from the ordinary ground program. -/
theorem dispatcher (D:Decider) (d:Fin D.k) (enter:Routine):∃Z:Routine,∃A e:ℕ,
    (∀(q:Word) (ev:Event) (t W:ℕ),enter.takes q ev.code t W→let P:=A*(q.length+1)^e
      ∃u≤P+t,Z.takes (fresh q) ev.code u (P+W)) ∧
    (∀(m:Move) (t W:ℕ),FileCall.Returns D d (Fields.word m.cur) (Fields.word m.op.wire) t W→
      let P:=A*((source m).length+m.op.wire.length+1)^e
      ∃u≤P+t,Z.takes (ground m.origin m.cur) (event m).code u (P+W)) ∧
    (∀r:Return,let P:=A*(r.body.length+1)^e
      ∃u≤P,Z.takes (resumed r.origin r.ctx r.answer) r.event.code u P):=by
  obtain ⟨G,B,b,walk⟩:=ground_machine D d
  obtain ⟨E,H,h,phase⟩:=Routines.marked enter G
  obtain ⟨R,r,K,k,ret⟩:=return_file.returns
  obtain ⟨Z,L,l,route⟩:=Routines.marked E ⟨R,r⟩
  have budget:PolyBound (fun n=>B*(n+1)^b+H*(n+1)^h+K*(n+1)^k+L*(n+2)^l):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=budget;refine ⟨Z,A,e,?_,?_,?_⟩
  · intro q ev t W yes
    obtain ⟨s,hs,first⟩:=phase false q ev.code t W yes
    obtain ⟨u,hu,last⟩:=route false (false::q) ev.code s _ first
    have cap:=pay q.length;dsimp only at cap
    change s≤H*(q.length+1)^_+t at hs
    change u≤L*(q.length+2)^_+s at hu
    exact ⟨u,by omega,space_mono last (by change L*(q.length+2)^l+(H*(q.length+1)^_+W)≤_;omega)⟩
  · intro m t W actual
    let n:=(source m).length+m.op.wire.length
    obtain ⟨s,hs,local_⟩:=walk m t W actual
    obtain ⟨z,hz,phase_⟩:=phase true (source m) (event m).code s _ local_
    obtain ⟨u,hu,last⟩:=route false (true::source m) (event m).code z _ phase_
    have h0:(source m).length≤n:=Nat.le_add_right ..
    have small:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right h0 1) h)
    have size_:=Nat.mul_le_mul_left L (Nat.pow_le_pow_left (Nat.add_le_add_right h0 2) l)
    have cap:=pay n;dsimp only at cap
    change s≤B*(n+1)^b+t at hs;change z≤H*((source m).length+1)^h+s at hz
    change u≤L*((source m).length+2)^l+z at hu
    refine ⟨u,show u≤A*(n+1)^e+t by omega,space_mono last ?_⟩
    change L*((source m).length+2)^l+(H*((source m).length+1)^h+(B*(n+1)^b+W))≤A*(n+1)^e+W
    omega
  · intro s
    obtain ⟨v,hv,printed⟩:=ret s
    obtain ⟨u,hu,final⟩:=route true s.body s.event.code v v printed
    have cap:=pay s.body.length;dsimp only at cap
    have l0:=Nat.mul_le_mul_left L (Nat.pow_le_pow_left (show s.body.length+1≤s.body.length+2 by omega) l)
    change u≤L*(s.body.length+1)^l+v at hu
    exact ⟨u,by omega,space_mono final (by omega)⟩

end Paper7.RegionHierarchy.Deployment.Demand.Suspend
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Suspend.dispatcher
