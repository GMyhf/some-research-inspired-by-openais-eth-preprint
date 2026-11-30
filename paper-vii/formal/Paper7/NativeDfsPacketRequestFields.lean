import Paper7.NativeDfsPacketRequestMasks
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphLabels NativeGraphTrial NativeGraphQuery
open Scan PortWords NativeDfsControl NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem expanded:Prints Request.source (fun a=>List.ofFn a.Y++List.ofFn a.X):=by
  have parts:=measuredMasks.both (copy Request.source).second.second
  have state_:Prints Request.source (fun a=>a.state.source):=parts.congr (fun a=>(input_word a.x a.y a.d a.g a.p a.σ).symm)
  exact (state_.then_ (Scatter.ordinary.reindex Request.state)).congr (fun _=>List.ofFn_add ..)

theorem full:Prints Request.source (fun a=>Fields.bits a.out):=by
  let patch:=fun a:Request=>SpinPatch.graph a.x a.y a.oldY a.oldX a.Y a.X
  have geo:Prints Request.source (fun a=>(patch a).raw):=(copy Request.source).first.second.first.congr
    (fun a=>(SpinPatch.graph_words a.x a.y a.oldY a.oldX a.Y a.X).1.symm)
  have start:Prints Request.source (fun a=>(patch a).source):=(commonField 0).both (geo.both expanded)
  have set_:= (start.then_ (SpinPatch.ordinary.reindex patch)).congr (fun a=>(SpinPatch.graph_words a.x a.y a.oldY a.oldX a.Y a.X).2)
  exact Files.frame _ _ _ _ actualFields (set_.append (copy Request.source).first.second.second)
end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.full
