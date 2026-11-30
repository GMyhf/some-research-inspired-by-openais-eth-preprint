import Paper7.RegionDemandFrameTable
import Paper7.NativeDfsPolynomialFiles
/-! Compile one split call site and its saved continuation. A loop consumes
the status bit produced by its original arithmetic update and advances with
the updated file at the same stack depth. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem tag_file {α:Type u} {x y:α→Word} (h:Computes x y) (flag:Bool):Computes x (fun a=>flag::y a):=
  h.then_ (((copy y).tag flag).computes)

theorem enter_file {α:Type u} (i:ℕ) {src out:α→Word} (read_:Prints src out):Prints src (fun x=>enter i (out x)):=
  ((constant src (Fields.unary i)).append read_).tag false

theorem save_file {α:Type u} (i:ℕ) {src out:α→Word} (read_:Prints src out):Prints src (fun x=>save i (out x)):=
  (constant src (Fields.unary i)).append read_

theorem callee {α:Type u} (to_ here:ℕ) {src req:α→Word} (ask:Computes src req):
    Computes src (fun x=>(call to_ here (req x) (src x)).code):=by
  let sent:=ask.then_ ((enter_file to_ (copy req)).computes)
  let waiting:Computes src (fun x=>save here (src x)):=(save_file here (copy src)).computes
  exact tag_file (tag_file (sent.both waiting) true) false

def loopEvent (here:ℕ) (last:Bool) (data:Word):Event:=if last then .complete data else .advance (enter here (false::data))

theorem loop_file {α:Type u} (here:ℕ) (last:α→Bool) (data:α→Word):
    Prints (fun x=>last x::data x) (fun x=>(loopEvent here (last x) (data x)).code):=by
  let flag:=NativeDfsLeaf.MaskFile.takeBit last data;let rest:=dropOne last data
  let cont:=((enter_file here (rest.tag false)).tag false).tag false
  apply (NativeDfsLeaf.MaskFile.choose flag (rest.tag true) cont).congr
  intro x;cases last x <;>rfl

structure CallSite {α:Type} (source req ans:α→Word) (ev:α→Event) (to_ here:ℕ) where
  routine:Routine
  A:ℕ
  e:ℕ
  start:∀x,let P:=A*((source x).length+1)^e
    ∃t≤P,routine.takes (false::source x) (call to_ here (req x) (source x)).code t P
  resume_:∀x,let s:=pair (source x) (ans x);let P:=A*(s.length+1)^e
    ∃t≤P,routine.takes (true::s) (ev x).code t P

theorem split {α:Type} (source req ans:α→Word) (ev:α→Event) (to_ here:ℕ)
    (send:Computes source req) (next:Computes (fun x=>pair (ans x) (source x)) (fun x=>(ev x).code)):
    Nonempty (CallSite source req ans ev to_ here):=by
  obtain ⟨E,i,B,b,first⟩:=callee to_ here send
  let rs:=fun x=>pair (source x) (ans x)
  have swap:Prints rs (fun x=>pair (ans x) (source x)):=(copy rs).second.both (copy rs).first
  obtain ⟨F,f,H,h,final⟩:=swap.computes.then_ next
  obtain ⟨Z,G,g,routed⟩:=Routines.marked ⟨E,i⟩ ⟨F,f⟩
  have poly:PolyBound (fun n=>B*(n+1)^b+H*(n+1)^h+G*(n+1)^g):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨⟨Z,A,e,?_,?_⟩⟩
  · intro x;obtain ⟨t,ht,go⟩:=first x
    let evt:=call to_ here (req x) (source x)
    obtain ⟨u,hu,ready⟩:=routed false (source x) evt.code t _ go
    have cap:=pay (source x).length;dsimp only at cap
    change u≤G*((source x).length+1)^g+t at hu
    exact ⟨u,by omega,space_mono ready (by omega)⟩
  · intro x;obtain ⟨t,ht,go⟩:=final x
    obtain ⟨u,hu,ready⟩:=routed true (rs x) (ev x).code t _ go
    have cap:=pay (rs x).length;dsimp only at cap
    change u≤G*((rs x).length+1)^g+t at hu
    exact ⟨u,show u≤A*((rs x).length+1)^e by omega,space_mono ready (show G*((rs x).length+1)^g+H*((rs x).length+1)^h≤A*((rs x).length+1)^e by omega)⟩

end Paper7.RegionHierarchy.Deployment.Demand.Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Frames.split
