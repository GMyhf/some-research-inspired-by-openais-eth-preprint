import Paper7.NativeDfsExtensionTicket
import Paper7.NativeDfsStoredPacketPins
import Paper7.NativeDfsHistoryWord

/-! Each new right-hand vertex is the original retained packet. Its frozen
source has the same ordered port lookup and the actual selected field payload.
The original packet counter and fixed ordinary machine charge the value at
its birth precision before the next coordinate-wise lift. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativeGraphLabels NativeDfsSchedule
open NativeDfsLeaf NativeDfsLeaf.LocalCall NativePackets
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Packet where
  ticket : Ticket
  p : Fin ticket.issued.names

abbrev Packet.geom (b : Packet) : NativeDfsActive.Birth := ⟨b.ticket.issued,b.p⟩
abbrev Packet.q (b : Packet) := b.geom.q
abbrev Packet.ports (b : Packet) := b.geom.ports

def Packet.create (b : Packet) (bits : List Bool) : Created :=
  let z := b.ticket
  {site:=b.q.s,f:=z.profile.f,hm:=z.profile.monic,n:=z.profile.n,deg:=z.profile.deg,w:=z.issued.w,ell:=1,K:=z.issued.w-1,
    arg:=z.arg.arg,p:=b.p,d:=b.q.d,g:=b.q.g,beta:=z.issued.beta,t:=b.q.at_.point.val,
    keep:=NativeShadow.active b.q.at_.point,usable:=z.issued.usable,
    B:=b.q.z.B,name:=b.geom.bounded,spins:=PortWords.spread b.geom.own b.p bits}

def Packet.lookup (b : Packet) (bits : List Bool) := Files.pair b.ticket.descriptor
  (Files.pair (CircuitEncoding.Code.field b.q.z.B b.p.val) bits)

theorem Packet.source (b : Packet) (bits : List Bool) (ports : bits.length=b.ports.length) :
    b.lookup bits=(b.create bits).req.source := by
  let c := b.create bits
  have id_ : c.req.id=CircuitEncoding.Code.field b.q.z.B b.p.val := rfl
  have word_ : c.req.portword=bits := PortWords.spread_word b.geom.own b.p bits ports
  change Files.pair b.ticket.descriptor (Files.pair (CircuitEncoding.Code.field b.q.z.B b.p.val) bits)=
    Files.pair c.req.descriptor (Files.pair c.req.id c.req.portword)
  rw [id_,word_]
  apply congrArg (fun x=>Files.pair x (Files.pair (CircuitEncoding.Code.field b.q.z.B b.p.val) bits))
  apply congrArg (Files.pair · _)
  apply congrArg tuple
  funext j
  fin_cases j <;> rfl

theorem Packet.ordinary : ∃D : Decider,∃d : Fin D.k,∃C k : ℕ,∀(b : Packet) (bits : List Bool),
    bits.length=b.ports.length→let c:=b.create bits
    let P:=C*((b.lookup bits).length+1)^k
    ∃t≤(c.count+1)*P,FileCall.Returns D d (Fields.word (b.lookup bits))
      (Fields.word (data b.ticket.profile.toProfile c.entry)) t P := by
  obtain ⟨D,d,C,k,act⟩ := created_file
  refine ⟨D,d,C,k,?_⟩
  intro b bits good
  rw [b.source bits good]
  exact act (b.create bits)

theorem Packet.pins (b : Packet) {R : Type} [CommRing R]
    (L : NativeDfsActive.Placed.Left b.q.s R) (H : NativeDfsActive.Placed.Right b.q.s R)
    (σ : Fin b.q.geometry.E→Bool) :
    (b.create (NativeDfsActive.Placed.BirthWord b.geom σ)).req.actual =
      SelectedRows.packetBits (NativeDfsActive.Placed.owns b.q.s L H b.q.d).tiles b.q.g
        (NativeDfsActive.Placed.view b.q L H σ) b.p :=
  NativeDfsActive.Placed.stored_pins b.geom L H σ

end Paper7.NativeDfsExtension
