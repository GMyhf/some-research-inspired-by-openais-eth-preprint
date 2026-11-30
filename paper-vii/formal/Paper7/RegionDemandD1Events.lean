import Paper7.RegionDemandD1Refinement
import Paper7.NativeDfsStackReplies
/-! The ordinary bit-file printer for every old D1 command. It appends
a physical return address to the retained parent before a group call. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

theorem moving_file (i:ℕ):Prints (Event.code∘Moving.event) (fun x=>(lift i x.event).code):=by
  let src:=Event.code∘Moving.event
  let out:=fun x:Moving=>(lift i x.event).code
  have code_:Prints src (fun x=>false::x.push_::x.data):=(copy src).congr (fun x=>by
    cases tag:x.push_ <;>simp [src,Moving.event,Moving.data,Event.code,tag])
  have rest:=code_.then_ (dropOne (fun _:Moving=>false) (fun x:Moving=>x.push_::x.data))
  have flag:=rest.then_ (NativeDfsLeaf.MaskFile.takeBit Moving.push_ Moving.data)
  have raw:=rest.then_ (dropOne Moving.push_ Moving.data)
  let left:=fun x:Moving=>{x with push_:=false};let right:=fun x:Moving=>{x with push_:=true}
  apply partition src out Moving.push_ flag left right
  · have c:Prints (src∘left) Moving.child:=raw.reindex left
    exact ((enter_file i c).tag false).tag false
  · have p:Prints (src∘right) (fun x=>pair x.child x.parent):=raw.reindex right
    exact (((enter_file i p.first).both (save_file i p.second)).tag true).tag false
  · rintro ⟨b,c,p,s,t⟩;cases b
    · exact Or.inl ⟨⟨false,c,p,s,t⟩,rfl,rfl⟩
    · exact Or.inr ⟨⟨true,c,p,s,t⟩,rfl,rfl⟩

theorem event_file (i:ℕ):Prints Event.code (fun e=>(lift i e).code):=by
  have bits:Prints Event.code (fun e=>e.done_::e.rest):=(copy Event.code).congr code_head
  have mark:=bits.then_ (NativeDfsLeaf.MaskFile.takeBit Event.done_ Event.rest)
  apply partition Event.code (fun e=>(lift i e).code) Event.done_ mark Moving.event Event.complete (moving_file i)
  · exact copy (Event.code∘Event.complete)
  · intro e;cases e with
    | advance s=>exact Or.inl ⟨⟨false,s,[],[],[]⟩,rfl,rfl⟩
    | descend c p=>exact Or.inl ⟨⟨true,c,p,[],[]⟩,rfl,rfl⟩
    | complete y=>exact Or.inr ⟨y,rfl,rfl⟩

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.event_file
