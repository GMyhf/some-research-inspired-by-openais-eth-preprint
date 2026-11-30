import Paper7.NativeDfsPacketMaskFile
import Paper7.NativeDfsInheritedSpins
/-! Compressing a side by its group and then selecting the packet
preserves the source wire order, including every duplicate pair of
endpoints occupying distinct physical edge slots. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativePhysicalSlots PortWords

theorem pick {A B:Type} (l:List A) (b:A→Bool) (f:A→B):
    l.flatMap (fun i=>if b i then [f i] else [])=(l.filter b).map f:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>cases h:b i <;>simp [h,ih]

theorem all_slots {A:Type} (b:Fin E→Bool) (f:Fin E→A):
    (List.ofFn (fun i=>if b i then [f i] else [])).flatten=(slots b).map f:=by
  rw [List.ofFn_eq_map,←List.flatMap_def];exact pick ..

def sideSpin (tag:Fin E→Fin G) (g:Fin G) (σ:Fin (amount tag g)→Bool) (i:Fin E):Bool:=
  if h:tag i=g then σ (number tag g ⟨i,h⟩) else false

theorem subsection (tag:Fin E→Fin G) (g:Fin G) (pk:Fin E→Bool) (σ:Fin (amount tag g)→Bool):
    (List.ofFn (fun j:Fin (amount tag g)=>if pk ((number tag g).symm j).val then [σ j] else [])).flatten=
      (slots (fun i=>flag tag g i && pk i)).map (sideSpin tag g σ):=by
  let f:=flag tag g;let out:=sideSpin tag g σ
  let field:=fun i:Fin E=>if pk i then [out i] else []
  have one:(List.ofFn (fun j:Fin (amount tag g)=>if pk ((number tag g).symm j).val then [σ j] else [])).flatten=(slots f).flatMap field:=by
    rw [Scan.cells];apply congrArg List.flatten;apply congrArg List.ofFn;funext j
    let e:={i:Fin E//tag i=g};let x:e:=(number tag g).symm j
    change (if pk x.val then [σ j] else [])=field x.val
    have same:out x.val=σ j:=by change (if h:tag x.val=g then σ (number tag g ⟨x.val,h⟩) else false)=_;rw [dif_pos x.property];exact congrArg σ ((number tag g).apply_symm_apply j)
    change _=(if pk x.val then [out x.val] else []);rw [same]
  rw [one,pick]
  apply congrArg (List.map out);unfold slots
  rw [List.filter_filter];congr 1;funext i;exact Bool.and_comm ..

end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.subsection
