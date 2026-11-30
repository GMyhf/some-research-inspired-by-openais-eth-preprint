import Paper7.NativeDfsPacketHeaderValues
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphLabels NativeGraphTrial NativeGraphQuery
open Scan PortWords NativeDfsControl NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem measuredMasks:Prints Request.source (fun a=>masks a.x a.y a.d a.g a.p):=by
  let ps:=fun a:Request=>parentDims a.E a.V a.H a.a a.d.val a.g.val a.p.val
  have src:=Files.frame Request.source (by decide:14≤252) ps Request.base maskFields (copy Request.source).first.second.first
  obtain ⟨D,o,F,A,e,clk,print⟩:=ordinary
  exact src.raw clk (fun a=>print _ _ _ _ a.x a.y a.oldY a.oldX a.d a.g a.p a.words_)

end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.measuredMasks
