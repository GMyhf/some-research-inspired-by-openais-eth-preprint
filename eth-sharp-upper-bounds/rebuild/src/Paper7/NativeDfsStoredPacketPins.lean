import Paper7.NativeDfsInheritedEmbedding
import Paper7.NativeDfsPostedCreation
import Paper7.NativeDfsPacketChildAssignment
/-! Spreading a queried packet word over a zero background preserves
every incident bit. The stored creation's argument is exactly the
original child assignment on both complete lists of local ports. -/
noncomputable section
namespace Paper7.NativeDfsActive.Placed
open NativeDfsNetwork NativeDfsNetwork.PacketPorts NativeDfsNetwork.PortWords
open NativeNetwork NativePhysicalSlots.Packing SelectedRows NativePackets

variable (b:Birth) {R:Type} [CommRing R] (L:Left b.q.s R) (H:Right b.q.s R)
abbrev BirthWord (σ:Fin b.q.geometry.E→Bool):=word b.own b.p σ
abbrev actual (σ:Fin b.q.geometry.E→Bool):=(b.create (BirthWord b σ)).req.actual

omit [CommRing R] in
theorem spread_selected (σ:Fin b.q.geometry.E→Bool) (e:ChildEdge (pack b.q.s L H) (owns b.q.s L H b.q.d) b.q.g)
    (at_:packetVertex (pack b.q.s L H) (owns b.q.s L H b.q.d) b.q.g e=b.p):
    spread b.own b.p (BirthWord b σ) (names b.q L H e)=σ (names b.q L H e):=by
  apply spread_at
  let q:=b.q
  have loc:=new_at q.s.x q.s.y L H (placement q.s.tag) (unique q.s.tag) (syms q.s q.d)
    q.r q.c (fun x=>(port_labels q.s.tag x q.d).1) (fun x=>(port_labels q.s.tag x q.d).2) q.g e
  exact loc.symm.trans at_

theorem stored_pins (σ:Fin b.q.geometry.E→Bool):
    actual b σ=packetBits (owns b.q.s L H b.q.d).tiles b.q.g (view b.q L H σ) b.p:=by
  let c:=b.create (BirthWord b σ)
  have same:=child_assignment c.req L H
  refine same.trans (Prod.ext ?_ ?_)
  · funext i
    exact spread_selected b L H σ (.inl ⟨b.p,i⟩) rfl
  · funext j
    exact spread_selected b L H σ (.inr ⟨b.p,j.1,j.2⟩) rfl
end Paper7.NativeDfsActive.Placed
#print axioms Paper7.NativeDfsActive.Placed.stored_pins
