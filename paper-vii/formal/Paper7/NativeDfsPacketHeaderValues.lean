import Paper7.NativeDfsPacketRequestHeader
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphLabels NativeGraphTrial NativeGraphQuery
open Scan PortWords NativeDfsControl NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem replace_packet (E V H a w l n d K p g t:ℕ) (j:Fin 14):
    given E V H a w l n d K p g t 0 0 j=if j=9 then p else given E V H a w l n d K 0 g t 0 0 j:=by
  fin_cases j <;>rfl

def keepField (j:Fin 14):Bool:=decide (j.val<4 ∨ j=7 ∨ j=10)

theorem mask_field (E V H a w l n d K p g t:ℕ) (j:Fin 14):
    parentDims E V H a d g p j=if j=9 then p else if keepField j then given E V H a w l n d K 0 g t 0 0 j else 0:=by
  fin_cases j <;>rfl

attribute [local irreducible] Request.source

theorem actualFields (j:Fin 14):Prints Request.source (fun a=>tally (a.values j)):=by
  by_cases h:j=9
  · exact packetIndex.congr (fun r=>congrArg tally ((replace_packet r.E r.V r.H r.a r.w r.ell r.n r.d.val r.K r.p.val r.g.val r.t j).trans (if_pos h)).symm)
  · exact (commonField j).congr (fun r=>congrArg tally ((replace_packet r.E r.V r.H r.a r.w r.ell r.n r.d.val r.K r.p.val r.g.val r.t j).trans (if_neg h)).symm)

theorem maskFields (j:Fin 14):Prints Request.source (fun a=>tally (parentDims a.E a.V a.H a.a a.d.val a.g.val a.p.val j)):=by
  let rule (r:Request):=mask_field r.E r.V r.H r.a r.w r.ell r.n r.d.val r.K r.p.val r.g.val r.t j
  by_cases h:j=9
  · exact packetIndex.congr (fun r=>congrArg tally ((rule r).trans (if_pos h)).symm)
  · by_cases k:keepField j=true
    · exact (commonField j).congr (fun r=>congrArg tally (((rule r).trans (if_neg h)).trans (if_pos k)).symm)
    · exact (constant Request.source (tally 0)).congr (fun r=>congrArg tally (((rule r).trans (if_neg h)).trans (if_neg k)).symm)
end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.maskFields
