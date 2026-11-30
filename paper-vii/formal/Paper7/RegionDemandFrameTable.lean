import Paper7.RegionDemandStackDialogue
import Paper7.NativeDfsUnaryRecordList
/-! One finite dispatcher for D2 phases, including entry and return to
any saved phase. The whole ancestor tail remains in the ordinary shared
stack. Each phase sees its own original bits and the full child result. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def save (i:ℕ) (data:Word):Word:=Fields.unary i++data
def enter (i:ℕ) (data:Word):Word:=false::save i data
def back (i:ℕ) (data answer:Word):Word:=StackFile.resume (save i data) answer
def call (i j:ℕ) (req saved:Word):Event:=.descend (enter i req) (save j saved)

structure Packet (n:ℕ) where
  phase:Fin n
  returning:Bool
  data:Word
  answer:Word

def Packet.body (p:Packet n):Word:=if p.returning then pair (save p.phase p.data) p.answer else save p.phase p.data
def Packet.file (p:Packet n):Word:=p.returning::p.body
def Packet.raw (p:Packet n):Word:=if p.returning then pair p.data p.answer else p.data
def Packet.local (p:Packet n):Word:=p.returning::p.raw
def Packet.routed (p:Packet n):Word:=Fields.unary p.phase.val++p.local

theorem marker {α:Type u} {src:α→Word} {n:α→ℕ} (read_:Prints src (fun x=>tally (n x))):
    Prints src (fun x=>Fields.unary (n x)):=read_.append (constant src [false])

theorem route (n:ℕ):Prints (Packet.file (n:=n)) Packet.routed:=by
  let src:=Packet.file (n:=n)
  let init:=fun p:Packet n=>{p with returning:=false}
  let finished:=fun p:Packet n=>{p with returning:=true}
  have bit:=NativeDfsLeaf.MaskFile.takeBit (Packet.returning (n:=n)) Packet.body
  apply partition src Packet.routed Packet.returning bit init finished
  · have raw:Prints (src∘init) (fun p=>save p.phase p.data):=dropOne (fun _:Packet n=>false) _
    have nr:=raw.then_ (unaryHead (fun p:Packet n=>p.phase.val) Packet.data)
    have data:=raw.then_ (unaryTail (fun p:Packet n=>p.phase.val) Packet.data)
    exact (marker nr).append (data.tag false)
  · have raw:Prints (src∘finished) (fun p=>pair (save p.phase p.data) p.answer):=dropOne (fun _:Packet n=>true) _
    have nr:=raw.first.then_ (unaryHead (fun p:Packet n=>p.phase.val) Packet.data)
    have data:=raw.first.then_ (unaryTail (fun p:Packet n=>p.phase.val) Packet.data)
    exact (marker nr).append ((data.both raw.second).tag true)
  · intro p;rcases p with ⟨i,flag,data,ans⟩;cases flag
    · exact Or.inl ⟨⟨i,false,data,ans⟩,rfl,rfl⟩
    · exact Or.inr ⟨⟨i,true,data,ans⟩,rfl,rfl⟩

theorem local_length (p:Packet n):p.local.length≤p.file.length:=by
  simp only [Packet.local,Packet.file,Packet.body,Packet.raw,save,List.length_cons]
  cases p.returning <;> simp only [Bool.false_eq_true,if_false,if_true,NativeDfsLeaf.Product.pair_size,
    List.length_append,ResidueSegments.unary_length] <;> omega

structure Table (stages:Fin n→Routine) where
  routine:Routine
  A:ℕ
  e:ℕ
  run_:∀(p:Packet n) (ev:Event) (t W:ℕ),(stages p.phase).takes p.local ev.code t W→
    let P:=A*(p.file.length+1)^e
    ∃v≤P+t,routine.takes p.file ev.code v (P+W)

theorem assembled (default_:Routine) (stages:Fin n→Routine):Nonempty (Table stages):=by
  obtain ⟨S,K,k,select⟩:=Routines.tagged default_ stages
  obtain ⟨Z,o,B,b,front⟩:=forward (route n) S.device S.out
  have poly:PolyBound (fun n=>B*(n+1)^b+1+K*(n+1)^k):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨⟨⟨Z,o⟩,A,e,?_⟩⟩
  intro p ev t W act
  obtain ⟨s,hs,chosen⟩:=select p.phase p.local ev.code t W act
  obtain ⟨u,hu,go⟩:=front p _ s _ chosen
  have fee:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right (local_length p) 1) k)
  have cost:=pay p.file.length;dsimp only at cost
  change s≤K*(p.local.length+1)^k+t at hs
  change u≤B*(p.file.length+1)^b+1+s at hu
  exact ⟨u,by omega,space_mono go (by omega)⟩

theorem entering {ops:Fin n→Routine} (m:Table ops) (i:Fin n) (src:Word) (evt:Event) (t W:ℕ)
    (called:(ops i).takes (false::src) evt.code t W):
    let x:=enter i src;let P:=m.A*(x.length+1)^m.e
    ∃v≤P+t,m.routine.takes x evt.code v (P+W):=m.run_ ⟨i,false,src,[]⟩ evt t W called

theorem returning {ops:Fin n→Routine} (m:Table ops) (i:Fin n) (ctx ans:Word) (evt:Event) (t W:ℕ)
    (called:(ops i).takes (true::pair ctx ans) evt.code t W):
    let x:=back i ctx ans;let P:=m.A*(x.length+1)^m.e
    ∃v≤P+t,m.routine.takes x evt.code v (P+W):=m.run_ ⟨i,true,ctx,ans⟩ evt t W called

end Paper7.RegionHierarchy.Deployment.Demand.Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Frames.assembled
