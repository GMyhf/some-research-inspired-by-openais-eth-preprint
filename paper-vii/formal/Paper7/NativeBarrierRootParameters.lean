import Paper7.NativeBarrierRootParameterValues

/-! The complete parent header is constructed from the original size
and switches, and is connected to the actual full root reconstruction. -/
noncomputable section
namespace Paper7.NativeBarrierFamily.Source
open NativeBarrierRecovery NativeBarrier NativeBarrierGeometry
open NativeDfsControl.Files NativeDfsLagrange.Original

attribute [local irreducible] Prints Computes

theorem parameter_file (j:Fin 7):Prints source (fun i=>tally (params i j)):=by
  fin_cases j
  · exact mass_file
  · exact packet_file
  · exact exponent_file
  · exact share_file
  · exact height_file
  · exact precision_file
  · exact coordinates_file

theorem parent_file:Prints source (fun i=>(root i.1 i.2).parent.source):=by
  have printed:=frame source (by decide:7≤252) params (fun _=>[]) parameter_file (constant source [])
  apply printed.congr
  intro i
  change rawSource (by decide:7≤252) (params i) []=
    rawSource (by decide:7≤252) (root i.1 i.2).parent.params []
  rw [parent_params]

theorem root_params_file:Prints source (fun i=>tuple (root i.1 i.2).params):=by
  apply tuple_written source (fun i=>(root i.1 i.2).params)
  intro j
  fin_cases j
  · exact square_file
  · exact constant source (tally 1)
  · exact size_file

theorem root_file:Prints source (fun i=>(root i.1 i.2).source):=
  parent_file.both (root_params_file.both switches_file)

theorem original:Computes source (fun i=>(root i.1 i.2).answer):=
  root_file.computes.then_ NativeBarrierFamily.original

theorem source_length (i:Input_):(source i).length=4*i.1.h+1:=by
  simp only [source,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,
    NativeBarrierSource.switches_length]
  omega

end Paper7.NativeBarrierFamily.Source
#print axioms Paper7.NativeBarrierFamily.Source.original
