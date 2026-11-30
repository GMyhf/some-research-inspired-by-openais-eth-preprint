import Paper7.NativeDfsStackFile
import Paper7.NativeDfsFilePartition
/-! Decode the two actual command bits of a finite frame operation,
push its parent on descent, and pop once on a child's return. The
last completed frame supplies the true stop bit to the controller. -/
namespace Paper7.NativeDfsControl.StackFile
open Files

def Event.done_:Event→Bool
  | .complete _=>true
  | _=>false

def Event.rest:Event→Word
  | .advance s=>false::s
  | .descend c p=>true::pair c p
  | .complete v=>v

theorem code_head (e:Event):e.code=e.done_::e.rest:=by cases e <;>rfl

structure Moving where
  push_:Bool
  child:Word
  parent:Word
  caller:Word
  path:List Word

def Moving.event (x:Moving):Event:=if x.push_ then .descend x.child x.parent else .advance x.child
def Moving.response (x:Moving):Response:=⟨x.event,x.caller,x.path⟩
def Moving.data (x:Moving):Word:=if x.push_ then pair x.child x.parent else x.child

theorem moving:Prints (Response.reply∘Moving.response) (Response.out∘Moving.response):=by
  let src:=Response.reply∘Moving.response;let out:=Response.out∘Moving.response
  have code_:Prints src (fun x=>false::x.push_::x.data):=(copy src).first.congr (fun x=>by cases flag:x.push_ <;>simp [Moving.event,Moving.response,Event.code,Moving.data,flag])
  have rest:=code_.then_ (dropOne (fun _:Moving=>false) (fun x:Moving=>x.push_::x.data))
  have flag:=rest.then_ (NativeDfsLeaf.MaskFile.takeBit Moving.push_ Moving.data)
  have raw:=rest.then_ (dropOne Moving.push_ Moving.data)
  have prior:=pending.reindex Moving.response
  let a:=fun x:Moving=>{x with push_:=false};let d:=fun x:Moving=>{x with push_:=true}
  apply partition src out Moving.push_ flag a d
  · have c:Prints (src∘a) Moving.child:=raw.reindex a
    exact (c.both (prior.reindex a)).tag false
  · have p:Prints (src∘d) (fun x=>pair x.child x.parent):=raw.reindex d
    have added:Prints (src∘d) (fun x=>stack (x.parent::x.path)):=(p.second.both (prior.reindex d)).tag true
    exact (p.first.both added).tag false
  · intro x;rcases x with ⟨b,c,p,s,t⟩;cases b
    · exact Or.inl ⟨⟨false,c,p,s,t⟩,rfl,rfl⟩
    · exact Or.inr ⟨⟨true,c,p,s,t⟩,rfl,rfl⟩

structure Complete where
  y:Word
  caller:Word
  path:List Word

def Complete.response (x:Complete):Response:=⟨.complete x.y,x.caller,x.path⟩

theorem returning:Prints (Response.reply∘Complete.response) (Response.out∘Complete.response):=by
  let src:=Response.reply∘Complete.response;let out:=Response.out∘Complete.response
  let tag:=fun x:Complete=>decide (x.path=[])
  have data:Prints src Complete.y:=(copy src).first.then_ (dropOne (fun _:Complete=>true) Complete.y)
  have remaining:=pending.reindex Complete.response
  have empty_:Prints src (fun x=>[tag x]):=by
    apply (remaining.ifEmpty (constant src [true]) (constant src [false])).congr
    intro x;cases sides:x.path with
    | nil=>simp [Response.saved,Complete.response,stack,tag,sides]
    | cons p t=>simp [Response.saved,Complete.response,stack,tag,sides]
  let old:=fun q:Word×Complete=>{q.2 with path:=q.1::q.2.path};let root:=fun x:Complete=>{x with path:=[]}
  apply partition src out tag empty_ old root
  · have st:Prints (src∘old) (fun q:Word×Complete=>true::pair q.1 (stack q.2.path)):=remaining.reindex old
    have fields_:=st.then_ (dropOne (fun _:Word×Complete=>true) (fun q=>pair q.1 (stack q.2.path)))
    have r:Prints (src∘old) (fun q=>resume q.1 q.2.y):=(fields_.first.both (data.reindex old)).tag true
    exact (r.both fields_.second).tag false
  · exact (data.reindex root).tag true
  · rintro ⟨value,c,xs⟩;cases xs with
    | nil=>exact Or.inr ⟨⟨value,c,[]⟩,rfl,rfl⟩
    | cons p t=>exact Or.inl ⟨(p,⟨value,c,t⟩),rfl,rfl⟩

theorem decoded:Prints Response.reply Response.out:=by
  have code_:Prints Response.reply (fun a=>a.event.done_::a.event.rest):=(copy Response.reply).first.congr (fun a=>code_head a.event)
  have head:=code_.then_ (NativeDfsLeaf.MaskFile.takeBit (fun a:Response=>a.event.done_) (fun a=>a.event.rest))
  apply partition Response.reply Response.out (fun a=>a.event.done_) head Moving.response Complete.response moving returning
  rintro ⟨e,c,ss⟩;cases e with
  | advance s=>exact Or.inl ⟨⟨false,s,[],c,ss⟩,rfl,rfl⟩
  | descend child p=>exact Or.inl ⟨⟨true,child,p,c,ss⟩,rfl,rfl⟩
  | complete y=>exact Or.inr ⟨⟨y,c,ss⟩,rfl,rfl⟩
end Paper7.NativeDfsControl.StackFile
#print axioms Paper7.NativeDfsControl.StackFile.decoded
