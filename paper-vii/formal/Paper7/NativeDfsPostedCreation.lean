import Paper7.NativeDfsActiveTicket
import Paper7.NativeDfsBirthWord
import Paper7.NativeDfsLocalReplies
/-! Each new vertex resolves to the immutable record actually
stamped by the parent. The work machine can reconstruct an incident
word with its original order; missing edge bits never need to be
supplied by the leaf query. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsNetwork NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativeGraphLabels NativeDfsSchedule
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

def Ticket.names (z:Ticket):ℕ:=packets z.q.s.tag
section Record
attribute [local irreducible] Ticket.names
structure Birth where
  ticket:Ticket
  p:Fin ticket.names
end Record

abbrev Birth.z (b:Birth):=b.ticket
abbrev Birth.q (b:Birth):=b.z.q
abbrev Birth.x (b:Birth):=b.q.s.x
abbrev Birth.y (b:Birth):=b.q.s.y
abbrev Birth.own (b:Birth):=owner b.x b.y b.q.d b.q.g
abbrev Birth.ports (b:Birth):=slots (PortWords.incidents b.own b.p)

attribute [local irreducible] graphTag packets labels Group.geometry Ticket.descriptor Ticket.record

theorem Birth.bounded (b:Birth):b.p.val≤b.q.z.B:=by
  let s:=b.q.s
  have h:packets s.tag≤3*s.E:=(Directory.File.sizes s.E s.V s.H s.scale s.delta s.depth s.x s.y s.pos s.large s.active s.left s.right).2.1
  have cap:=b.q.size_
  change Directory.charge (s.V+s.H) s.E≤Directory.charge b.q.z.rootV b.q.z.rootE at cap
  change b.p.val≤Directory.charge b.q.z.rootV b.q.z.rootE+1
  have hp:b.p.val<packets s.tag:=b.p.isLt
  unfold Directory.charge at cap ⊢;omega

def Birth.create (b:Birth) (bits:List Bool):Created:=
  let z:=b.z
  {site:=b.q.s,f:=z.arg.f,hm:=z.arg.hm,n:=z.arg.n,deg:=z.arg.deg,w:=z.w,ell:=z.visit.ell,K:=z.w-1,arg:=z.arg.arg,
   p:=b.p,d:=b.q.d,g:=b.q.g,beta:=z.beta,t:=b.q.at_.point.val,keep:=NativeShadow.active b.q.at_.point,usable:=z.usable,
   B:=b.q.z.B,name:=b.bounded,spins:=PortWords.spread b.own b.p bits}

def Birth.meta (b:Birth) (bits:List Bool) (w:ℕ) (fit:b.z.w≤w):LocalCall.CreatedEntry:=
  let c:=b.create bits
  ⟨c.f,c.hm,c.n,c.deg,c.w,w,c.ell,fit,b.z.descriptor,CircuitEncoding.Code.field b.q.z.B b.p.val,bits,c.entry⟩

theorem Birth.descriptor (b:Birth) (bits:List Bool):(b.create bits).req.descriptor=b.z.descriptor:=by unfold Ticket.descriptor;rfl

theorem Birth.request (b:Birth) (bits:List Bool) (w:ℕ) (fit:b.z.w≤w) (ordered:bits.length=b.ports.length):
    (b.meta bits w fit).metadata.request=(b.create bits).req.source:=by
  let c:=b.create bits
  have id_:c.req.id=CircuitEncoding.Code.field b.q.z.B b.p.val:=rfl
  have word_:c.req.portword=bits:=PortWords.spread_word b.own b.p bits ordered
  change Files.pair b.z.descriptor (Files.pair (CircuitEncoding.Code.field b.q.z.B b.p.val) bits)=
    Files.pair c.req.descriptor (Files.pair c.req.id c.req.portword)
  rw [b.descriptor bits,id_,word_]

theorem Birth.record (b:Birth) (bits:List Bool) (w:ℕ) (fit:b.z.w≤w):true::(b.meta bits w fit).metadata.record=b.z.record:=by unfold Ticket.record;rfl

theorem Birth.ordinary:∃D:Decider,∃d:Fin D.k,∃C e:ℕ,∀(b:Birth) (bits:List Bool) (w:ℕ) (fit:b.z.w≤w),
    bits.length=b.ports.length→
    let job:=b.meta bits w fit;let q:=(b.create bits);let P:=C*(job.metadata.request.length+1)^e
    ∃t≤(q.count+1)*P,FileCall.Returns D d (Fields.word job.metadata.request) (Fields.word job.answer) t P:=by
  obtain ⟨D,d,C,e,go⟩:=created_file
  refine ⟨D,d,C,e,?_⟩;intro b bits w fit ok job q P
  have eq:=b.request bits w fit ok
  dsimp only [P];change ∃t≤(q.count+1)*(C*(job.metadata.request.length+1)^e),FileCall.Returns D d (Fields.word job.metadata.request)
    (Fields.word q.result) t (C*(job.metadata.request.length+1)^e)
  change job.metadata.request=q.req.source at eq;rw [eq];exact go q
end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.Birth.ordinary
