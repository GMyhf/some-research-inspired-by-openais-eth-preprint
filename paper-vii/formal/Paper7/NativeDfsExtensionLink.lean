import Paper7.NativeDfsExtensionRecurrent
import Paper7.NativeDfsExtensionSemantics
import Paper7.NativeDfsHistoryWord

/-! The local rows of a real child are exactly those of the inherited and
newly created terms of the original packing. The chosen field only affects
the numerical argument and the full coordinate tensor stored at birth. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History
open NativeDfsNetwork NativeDfsNetwork.PacketPorts NativeDfsNetwork.PortWords NativeDfsNetwork.Directory
open NativeDfsLeaf NativeNetwork NativePhysicalSlots.Packing NativeOrder NativePackets NativeTiles SelectedRows ModeLabels

structure Link where
  g : OriginalGraph
  input : Input g
  z : NativeDfsActive.Ticket
  tr : Trace g z.q.z.node
  rootScale : z.q.s.scale=g.s

abbrev Link.q (a : Link) := a.z.q
abbrev Link.field (a : Link) := a.input.profile
abbrev Link.ring (a : Link) := NativeOrder.Coeff a.field.f 1
abbrev Link.L (a : Link) : Placed.Left a.q.s a.ring := fun v b=>
  a.input.value a.q.z.node a.tr (Fin.castAdd a.q.s.H v) (portTable a.q.s.x v b)
abbrev Link.H (a : Link) : Placed.Right a.q.s a.ring := fun v b=>
  a.input.value a.q.z.node a.tr (Fin.natAdd a.q.s.V v) (portTable a.q.s.y v b)
abbrev Link.F (a : Link) := Placed.pack a.q.s a.L a.H
abbrev Link.O (a : Link) := Placed.owns a.q.s a.L a.H a.q.d
abbrev Link.ticket (a : Link) : Ticket := ⟨a.field,a.z,a.input.room _ a.rootScale⟩
abbrev Link.order (a : Link) := numericOrder a.field.monic (by rw [a.field.deg];omega) 1
def Link.post (a : Link) (p : Fin a.z.names) (x : Bits a.O.tiles a.q.g) : a.ring :=
  a.order.chosen a.z.w (SelectedPacket.entry a.O.tiles a.z.S a.q.d.isLt a.q.at_.point.val a.ticket.arg.arg
    a.z.beta p a.q.g (packetBits a.O.tiles a.q.g x p))
theorem Link.localized (a : Link) : PacketLocal a.F a.O a.q.g a.post := by
  intro p x y rows cols
  have eqn:packetBits a.O.tiles a.q.g x p=packetBits a.O.tiles a.q.g y p:=
    Prod.ext (funext rows) (funext fun t=>cols t.1 t.2)
  unfold Link.post
  rw [eqn]
abbrev Link.child (a : Link) := a.input.net a.z.next (History.next a.g a.z a.tr)

attribute [local irreducible] SelectedPacket.entry Input.value
theorem Link.new_table (a : Link) (p : Fin a.z.names) (σ : Fin a.q.geometry.E→Bool) :
    a.child.rval p σ=a.post p (Placed.view a.q a.L a.H σ) := by
  let b : Packet:=⟨a.ticket,p⟩
  change a.input.value a.z.next (History.next a.g a.z a.tr) (Fin.natAdd a.z.next.graph.V p)
    (portTable a.q.geometry.y p (fun e=>σ e.val))=_
  rw [port_table,a.input.new_entry a.z a.tr a.ticket.within_]
  let v:=SelectedPacket.entry a.O.tiles a.z.S a.q.d.isLt a.q.at_.point.val
    a.ticket.arg.arg a.z.beta p a.q.g ((b.create (Placed.BirthWord b.geom σ)).req.actual)
  refine (History.birth_choice a.field.f a.field.monic a.field.deg v).trans ?_
  apply congrArg (a.order.chosen a.z.w)
  exact congrArg (SelectedPacket.entry a.O.tiles a.z.S a.q.d.isLt a.q.at_.point.val
    a.ticket.arg.arg a.z.beta p a.q.g) (b.pins a.L a.H σ)

theorem Link.old_table (a : Link) (v : Fin a.q.geometry.V) (σ : Fin a.q.geometry.E→Bool) :
    a.child.lval v σ=oldTable a.F a.O a.q.g ((oldNumber a.q.r a.q.c a.q.g).symm v)
      (σ∘Placed.names a.q a.L a.H) := by
  let num:=oldNumber a.q.r a.q.c a.q.g
  obtain ⟨u,rfl⟩:=num.surjective v
  change a.input.value a.z.next (History.next a.g a.z a.tr) (Fin.castAdd a.z.next.graph.H (num u))
    (portTable a.q.geometry.x (num u) (fun e=>σ e.val))=oldTable a.F a.O a.q.g (num.symm (num u)) _
  rw [port_table,a.input.old_entry,num.symm_apply_apply]
  cases u with
  | inl v=>exact congrArg (a.input.value a.q.z.node a.tr (Fin.castAdd a.q.s.H v.val)) (Placed.row_ports a.q a.L a.H σ v).symm
  | inr z=>exact congrArg (a.input.value a.q.z.node a.tr (Fin.natAdd a.q.s.V z.val)) (Placed.col_ports a.q a.L a.H σ z).symm

theorem Link.attached (a : Link) : contraction a.child=contraction (attach a.F a.O a.q.g a.post a.localized) := by
  let q:=a.q
  refine Eq.trans ?_ (child_value q.s.x q.s.y a.L a.H (placement q.s.tag) (unique q.s.tag)
    (Placed.syms q.s q.d) q.r q.c (fun i=>(port_labels q.s.tag i q.d).1) (fun i=>(port_labels q.s.tag i q.d).2)
    q.g a.post a.localized)
  unfold contraction
  apply Finset.sum_congr (by ext;simp)
  intro σ _
  apply congrArg₂ (·*·)
  · exact Finset.prod_congr (by ext;simp) (fun v _=>a.old_table v σ)
  · exact Finset.prod_congr (by ext;simp) (fun p _=>a.new_table p σ)

end Paper7.NativeDfsExtension
