import Paper7.NativeDfsActivePoint
import Paper7.NativeDfsBareGraphPayload
/-! For one actual mesh point and group, the ordinary machine
recovers the exact new endpoints and regenerated vertex directory.
The active degree envelope is inherited even by empty groups. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsSchedule NativeDfsNetwork NativeDfsNetwork.PacketPorts
open NativeDfsNetwork.Directory.Creation NativePhysicalSlots.Packing NativeGraphLabels NativeGraphTrial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Group where
  at_:NodePoint
  g:Fin 64
  size_:Directory.charge (at_.parent.site.V+at_.parent.site.H) at_.parent.site.E≤Directory.charge at_.parent.rootV at_.parent.rootE
  depth_:at_.parent.site.depth+1<2^at_.parent.B

def Group.file (q:Group):Word:=Files.pair q.at_.file (tally q.g.val)
abbrev Group.z (q:Group):=q.at_.parent
abbrev Group.s (q:Group):=q.z.site
abbrev Group.d (q:Group):=Point.layer q.at_.point
abbrev Group.aNext (q:Group):=NativePrinted.exponent (q.s.scale/q.s.delta).log2 (q.s.depth+1)
abbrev Group.records (q:Group):=info q.s.x q.s.y q.d q.g q.aNext q.z.B (q.s.depth+1) q.z.origins
abbrev Group.r (q:Group):=Scan.rowGroup q.s.x q.s.y q.d
abbrev Group.c (q:Group):=Scan.colGroup q.s.x q.s.y q.d

theorem Group.parentFile:Prints Group.file (Parent.file∘Group.z):=(copy Group.file).first.first

theorem Group.sent:Prints Group.file (fun q=>Fields.bits (q.z.raw q.at_.point.val.val q.g.val)):=
  request Group.file Group.z (fun q=>q.at_.point.val.val) (fun q=>q.g.val) Group.parentFile (copy Group.file).first.second (copy Group.file).second

theorem Group.meta:Prints Group.file (fun q=>metadata q.z.B (q.s.depth+1) (q.s.V+q.s.H) q.z.origins):=by
  have parent:=Group.parentFile
  have w:=parent.then_ ((field 8).reindex Group.z)
  have d:=parent.then_ ((field 5).reindex Group.z)
  have B:Prints Group.file (fun q=>Fields.unary q.z.B):=w.append (constant Group.file [false])
  have h:Prints Group.file (fun q=>Fields.unary (q.s.depth+1)):=by
    apply (d.append (constant Group.file [true,false])).congr
    intro q
    change List.replicate q.s.depth true++[true,false]=List.replicate (q.s.depth+1) true++[false]
    rw [List.replicate_add,List.append_assoc];rfl
  exact B.append (h.append parent.second.second.first)

theorem Group.child:Prints Group.file (fun q=>q.records.result):=by
  obtain ⟨D,o,F,C,e,clk,out⟩:=Directory.Creation.original
  have src:=Group.sent.both Group.meta
  apply src.then_;refine ⟨D,o,F,C,e,clk,?_⟩;intro q
  exact out q.s.E q.s.V q.s.H q.s.scale q.s.delta q.s.depth q.z.rootV q.z.rootE q.s.x q.s.y q.s.Y q.s.X q.at_.point q.g q.z.origins
    q.s.pos q.s.large q.s.active q.s.left q.s.right q.size_ q.depth_

def Group.geometry (q:Group):BareGraph.Data:=
  ⟨childE q.s.x q.s.y q.r q.c q.g,childV q.r q.c q.g,packets q.s.tag,q.aNext,
    leftID q.s.x q.s.y q.r q.c q.g,rightID q.s.x q.s.y q.r q.c q.g (placement q.s.tag),fun _=>false,fun _=>false⟩

end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.Group.child
