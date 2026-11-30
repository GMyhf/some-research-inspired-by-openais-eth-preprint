import Paper7.RegionDemandFrameLocal
import Paper7.RegionDemandSite
/-! The ground program runs to its next real message, then either returns
its value or saves its original continuation and submits all successor
address bits to the regional phase. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.GroundFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

def event (region self:ℕ) (m:Move):Event:=if m.op.finish then .complete m.op.value else
  .descend (enter region m.request) (Frames.save self (pair m.origin m.op.value))

theorem written (region self:ℕ):Prints Suspend.packet (fun m=>(event region self m).code):=by
  let rd:=copy Suspend.packet;let value:=rd.first.second.first
  have origin:Prints Suspend.packet Move.origin:=rd.second.first
  let push_:=(((enter_file region (origin.both rd.first.second.second)).both (save_file self (origin.both value))).tag true).tag false
  let finish:=value.tag true
  have cap:Prints Suspend.packet (fun m=>stopWord m.op.finish):=rd.first.first
  apply (cap.ifEmpty push_ finish).congr;intro m
  cases ok:m.op.finish <;>simp only [stopWord,ok,event,if_true,if_false,Bool.false_eq_true,List.length_nil,List.length_cons,Nat.zero_add,Nat.one_ne_zero,Event.code,Move.request]

def ReturnBody (r:Suspend.Return):Word:=pair (pair r.origin r.ctx) r.answer
def restored (self:ℕ) (r:Suspend.Return):Event:=.advance (enter self (pair r.origin (continued r.ctx r.answer)))
theorem restore_file (self:ℕ):Prints ReturnBody (fun r=>(restored self r).code):=by
  let old:=copy ReturnBody
  exact ((enter_file self (old.first.first.both ((old.first.second.both old.second).tag true))).tag false).tag false

structure Driver (D:Decider) (d:Fin D.k) (region here:ℕ) where
  routine:Routine
  A:ℕ
  e:ℕ
  run_:∀(m:Move) (t W:ℕ),FileCall.Returns D d (Fields.word m.cur) (Fields.word m.op.wire) t W→
    let P:=A*((Suspend.source m).length+m.op.wire.length+1)^e
    ∃u≤P+t,routine.takes (false::Suspend.source m) (event region here m).code u (P+W)
  back_:∀r:Suspend.Return,let P:=A*((ReturnBody r).length+1)^e
    ∃u≤P,routine.takes (true::ReturnBody r) (restored here r).code u P

theorem driver (D:Decider) (d:Fin D.k) (region self:ℕ):Nonempty (Driver D d region self):=by
  obtain ⟨B,b,J,j,used⟩:=callback (copy Suspend.source).second (written region self) D d
  obtain ⟨T,t,H,h,rest⟩:=(restore_file self).computes
  obtain ⟨Z,G,g,route⟩:=Routines.marked ⟨B,b⟩ ⟨T,t⟩
  have poly:PolyBound (fun n=>J*(n+1)^j+H*(n+1)^h+G*(n+1)^g):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨⟨Z,A,e,?_,?_⟩⟩
  · intro m t W run_
    let n:=(Suspend.source m).length+m.op.wire.length;let P:=A*(n+1)^e;let U:=J*(n+1)^j
    obtain ⟨u,hu,ran⟩:=used m t W run_
    obtain ⟨v,hv,full⟩:=route false (Suspend.source m) _ u (U+W) ran
    have small:G*((Suspend.source m).length+1)^g≤G*(n+1)^g:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right ..) 1) g)
    have cap:U+H*(n+1)^h+G*(n+1)^g≤P:=pay n
    change u≤U+t at hu;change v≤G*((Suspend.source m).length+1)^g+u at hv
    exact ⟨v,show v≤P+t by omega,space_mono full (show G*((Suspend.source m).length+1)^g+(U+W)≤P+W by omega)⟩
  · intro r
    let n:=(ReturnBody r).length;let P:=A*(n+1)^e
    obtain ⟨u,hu,act⟩:=rest r
    obtain ⟨v,hv,go⟩:=route true (ReturnBody r) _ u (H*(n+1)^h) act
    have cap:J*(n+1)^j+H*(n+1)^h+G*(n+1)^g≤P:=pay n
    change u≤H*(n+1)^h at hu;change v≤G*(n+1)^g+u at hv
    exact ⟨v,show v≤P by omega,space_mono go (show G*(n+1)^g+H*(n+1)^h≤P by omega)⟩

def siteEvent (self:ℕ) (s:Site):Event:=.advance (enter self (pair s.row.origin (began s.argument)))

theorem site_request (self:ℕ):Nonempty (Emitter Site.source (siteEvent self)):=
  emit (((enter_file self Demand.site_request).tag false).tag false).computes

end Paper7.RegionHierarchy.Deployment.Demand.GroundFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.GroundFrames.driver
