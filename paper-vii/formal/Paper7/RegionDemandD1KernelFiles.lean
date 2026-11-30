import Paper7.RegionDemandD1Events
/-! The finite parser keeps the node/mesh distinction in the actual
control bytes. A completed node preparation transfers to the common
leaf evaluator; the terminal mesh result returns to the true caller. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

inductive Side where
  | start (x:Word)
  | reply (p answer:Word)

def Side.raw:Side→Word
  | .start x=>x
  | .reply p v=>StackFile.resume p v

def Side.file:Side→Word
  | .start x=>false::x
  | .reply p v=>StackFile.resume p v

theorem unpack:Prints Side.file Side.raw:=by
  let mark:Side→Bool:=fun s=>match s with|.start _=>false|.reply _ _=>true
  let body:Side→Word:=fun s=>match s with|.start x=>x|.reply p v=>pair p v
  have flag:Prints Side.file (fun s=>[mark s]):=by
    have h:Prints Side.file (fun s=>mark s::body s):=(copy Side.file).congr (by intro s;cases s <;>rfl)
    exact h.then_ (NativeDfsLeaf.MaskFile.takeBit mark body)
  let second:=fun p:Word×Word=>Side.reply p.1 p.2
  apply partition Side.file Side.raw mark flag Side.start second
  · exact dropOne (fun _:Word=>false) id
  · exact copy (Side.file∘second)
  · intro s;cases s with
    | start x=>exact Or.inl ⟨x,rfl,rfl⟩
    | reply p v=>exact Or.inr ⟨(p,v),rfl,rfl⟩

def adapt (i leaf:ℕ) (src:Word) (e:Event):Event:=match src,e with
  | false::false::_,.complete y=>.advance (enter leaf y)
  | _,_=>lift i e

structure Issued where
  first:Bool
  second:Bool
  data:Word
  event:Event

def Issued.word (a:Issued):Word:=a.first::a.second::a.data

theorem adapted (i leaf:ℕ):Prints (fun a:Issued=>pair a.event.code a.word) (fun a=>(adapt i leaf a.word a.event).code):=by
  let src:=fun a:Issued=>pair a.event.code a.word
  let rd:=copy src;let env:=rd.second;let e:=rd.first
  have hi:=env.then_ (NativeDfsLeaf.MaskFile.takeBit Issued.first (fun a=>a.second::a.data))
  have lo:Prints src (fun a=>[a.second]):=(env.then_ (dropOne Issued.first (fun a=>a.second::a.data))).then_ (NativeDfsLeaf.MaskFile.takeBit Issued.second Issued.data)
  have code_:Prints src (fun a=>a.event.done_::a.event.rest):=e.congr (fun a=>code_head a.event)
  have finished:=code_.then_ (NativeDfsLeaf.MaskFile.takeBit (fun a:Issued=>a.event.done_) (fun a=>a.event.rest))
  have value:=code_.then_ (dropOne (fun a:Issued=>a.event.done_) (fun a=>a.event.rest))
  let direct:=((enter_file leaf value).tag false).tag false
  let ordinary:=e.then_ ((event_file i).reindex Issued.event)
  apply (NativeDfsLeaf.MaskFile.choose hi ordinary
    (NativeDfsLeaf.MaskFile.choose lo ordinary (NativeDfsLeaf.MaskFile.choose finished direct ordinary))).congr
  rintro ⟨f,s,x,h⟩;cases f <;>cases s <;>cases h <;>rfl

theorem issued {x:Word} {e:Event} (h:2≤x.length):∃a:Issued,a.word=x ∧ a.event=e:=by
  cases x with
  | nil=>simp at h
  | cons f tail=>
    cases tail with
    | nil=>simp at h
    | cons s rest=>exact ⟨⟨f,s,rest,e⟩,rfl,rfl⟩

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.adapted
