import Paper7.NativeDfsExtensionLeafOps
import Paper7.NativeDfsMeshRunning

/-! The original geometric mesh and probe-reply routines carry a fixed
modulus file into their actual successor. A variable phase is decoded
from the unary opcode produced by the geometric routine. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Physical
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def carry {α : Type} (p : α→BinaryProfile) (s : α→Files.Word) (x : α) := Files.pair (p x).bytes (s x)
def goto (p : BinaryProfile) (phase : Phase) (payload : Files.Word) := Event.advance (wrap phase (Files.pair p.bytes payload))

theorem preserved {α : Type} (s : α→Files.Word) (p : α→BinaryProfile) (op : α→Phase) (x : α→Files.Word)
    (old : Prints s (fun i=>(Event.advance (wrap (op i) (x i))).code)) :
    Prints (carry p s) (fun i=>(goto (p i) (op i) (x i)).code) := by
  let src:=carry p s
  let t:=fun i=>Fields.unary (op i).id++x i
  have computed:=((copy src).second.then_ old)
  have three : Prints src (fun i=>false::false::false::t i) := computed
  have two:=three.then_ (dropOne (fun _:α=>false) (fun i=>false::false::t i))
  have one:=two.then_ (dropOne (fun _:α=>false) (fun i=>false::t i))
  have stream:=one.then_ (dropOne (fun _:α=>false) t)
  have fields:=stream.then_ (unarySplit (fun i=>(op i).id) x)
  have tag_:=fields.first.append (constant src [false])
  exact (((tag_.append ((copy src).first.both fields.second)).tag false).tag false).tag false

structure Sweep where
  profile : BinaryProfile
  geo : NativeDfsActive.Sweep
def Sweep.source := carry Sweep.profile (NativeDfsActive.Sweep.source ∘ Sweep.geo)
def Sweep.phase (a : Sweep) : Phase := match a.geo.remaining with | []=>.meshDone | _::_=>.probe
def Sweep.payload (a : Sweep) := match a.geo.remaining with
  | []=>a.geo.finish
  | t::rest=>(NativeDfsActive.Sweep.enter a.geo.parent t rest a.geo.table).source
def Sweep.event (a : Sweep) := goto a.profile a.phase a.payload
theorem Sweep.action : Prints Sweep.source (Event.code ∘ Sweep.event) := by
  apply preserved _ _ Sweep.phase Sweep.payload
  apply (NativeDfsActive.Sweep.step.reindex Sweep.geo).congr
  intro a
  cases h:a.geo.remaining <;>simp only [Function.comp_apply,NativeDfsActive.Sweep.out,Sweep.phase,Sweep.payload,h]
structure Begin where
  profile : BinaryProfile
  parent : NativeDfsActive.Parent
def Begin.source := carry Begin.profile (NativeDfsActive.Parent.rooted ∘ Begin.parent)
def Begin.initial (a : Begin) : Sweep := ⟨a.profile,⟨a.parent,a.parent.order,[]⟩⟩
theorem Begin.action : Prints Begin.source (fun a=>(Event.advance (wrap .mesh a.initial.source)).code) := by
  exact preserved _ Begin.profile (fun _=>.mesh) _ (NativeDfsActive.Sweep.begin_.reindex Begin.parent)
structure ProbeReply where
  profile : BinaryProfile
  geo : NativeDfsActive.ProbeReply
def ProbeReply.source := carry ProbeReply.profile (NativeDfsActive.ProbeReply.source ∘ ProbeReply.geo)
def ProbeReply.event (a : ProbeReply) := goto a.profile .probe a.geo.next.source
theorem ProbeReply.action : Prints ProbeReply.source (Event.code ∘ ProbeReply.event) := by
  exact preserved _ ProbeReply.profile (fun _=>.probe) _ (NativeDfsActive.ProbeReply.appended.reindex ProbeReply.geo)
end Paper7.NativeDfsExtension.Physical
