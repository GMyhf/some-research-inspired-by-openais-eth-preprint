import Paper7.NativeDfsStoredPacketPins
import Paper7.NativeDfsGeneratedLeaf
/-! The integral tensors recovered through a child's actual archive
are the physical attachment on the parent's packing. Both halves of
each spin configuration keep their original numbering. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsNetwork NativeNetwork NativeDfsNetwork.PacketPorts NativeDfsNetwork.PortWords
open NativeDfsNetwork.Directory NativeDfsLeaf NativeDfsLagrange.Original NativePhysicalSlots.Packing
open NativeOrder NativePackets NativeTiles SelectedRows ModeLabels
open scoped Polynomial

structure Link where
  h:Direct.Problem
  z:Ticket
  hist:Trace h.g z.q.z.node
  ok:Consistent h.g z.q.z.node hist

abbrev Link.q (a:Link):=a.z.q
abbrev Link.ring (a:Link):=Integral a.q.s.scale a.z.visit.ell
abbrev Link.L (a:Link):Placed.Left a.q.s a.ring:=fun v b=>
  value a.h a.q.z.node a.hist a.ok (Fin.castAdd a.q.s.H v) (portTable a.q.s.x v b)
abbrev Link.H (a:Link):Placed.Right a.q.s a.ring:=fun w b=>
  value a.h a.q.z.node a.hist a.ok (Fin.natAdd a.q.s.V w) (portTable a.q.s.y w b)
abbrev Link.F (a:Link):=Placed.pack a.q.s a.L a.H
abbrev Link.O (a:Link):=Placed.owns a.q.s a.L a.H a.q.d
def Link.site (a:Link):Leaf:=
  ⟨a.h,⟨a.z.next,a.q.z.rootV,a.q.z.rootE,rfl⟩,next a.h.g a.z a.hist,a.ok.descend a.h.g a.z⟩
abbrev Link.D (a:Link):=numericOrder (PermissionModulusLift.monic a.q.s.scale)
  (show 0<(PermissionModulusLift.lifted a.q.s.scale).natDegree by rw [real_degree];omega) a.z.visit.ell

def Link.post (a:Link) (p:Fin a.z.names) (x:Bits a.O.tiles a.q.g):a.ring:=
  a.D.chosen a.z.w (SelectedPacket.entry a.O.tiles a.z.S a.q.d.isLt a.q.at_.point.val
    a.z.arg.arg a.z.beta p a.q.g (packetBits a.O.tiles a.q.g x p))

theorem Link.localized (a:Link):PacketLocal a.F a.O a.q.g a.post:=by
  intro p x y rows cols
  have eq:packetBits a.O.tiles a.q.g x p=packetBits a.O.tiles a.q.g y p:=
    Prod.ext (funext rows) (funext fun t=>cols t.1 t.2)
  unfold Link.post
  rw [eq]

attribute [local irreducible] SelectedPacket.entry value PermissionModulusLift.lifted NativeOrder.numericOrder

theorem birth_choice (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n w ell:ℕ}
    (deg:f.natDegree=n+1) (x:NativeWords.Word (NativeOrder.Coeff f ell) w):
    Placed.birthIntegral f hm deg ((NativeWordJet.equiv (AdjoinRoot f) w ell) x)=
      (numericOrder hm (by omega) ell).chosen w x:=by
  unfold Placed.birthIntegral
  rw [RingEquiv.symm_apply_apply]

theorem Link.right (a:Link) (p:Fin a.z.names) (σ:Fin a.q.geometry.E→Bool):
    a.site.network.rval p σ=a.post p (Placed.view a.q a.L a.H σ):=by
  let b:Birth:=⟨a.z,p⟩
  change value a.h a.z.next (next a.h.g a.z a.hist) (a.ok.descend a.h.g a.z) (Fin.natAdd a.z.next.graph.V p)
    (portTable a.q.geometry.y p (fun e=>σ e.val))=_
  rw [port_table,new_value a.h a.z a.hist a.ok]
  let f:=PermissionModulusLift.lifted a.q.s.scale
  let v:=SelectedPacket.entry a.O.tiles a.z.S a.q.d.isLt a.q.at_.point.val
    a.z.arg.arg a.z.beta p a.q.g (Placed.actual b σ)
  refine (birth_choice f (PermissionModulusLift.monic a.q.s.scale) (real_degree a.q.s.scale) v).trans ?_
  apply congrArg (a.D.chosen a.z.w)
  exact congrArg (SelectedPacket.entry a.O.tiles a.z.S a.q.d.isLt a.q.at_.point.val
    a.z.arg.arg a.z.beta p a.q.g) (Placed.stored_pins b a.L a.H σ)

theorem Link.left (a:Link) (v:Fin a.q.geometry.V) (σ:Fin a.q.geometry.E→Bool):
    a.site.network.lval v σ=oldTable a.F a.O a.q.g ((oldNumber a.q.r a.q.c a.q.g).symm v)
      (σ∘Placed.names a.q a.L a.H):=by
  let num:=oldNumber a.q.r a.q.c a.q.g
  obtain ⟨u,rfl⟩:=num.surjective v
  change value a.h a.z.next (next a.h.g a.z a.hist) (a.ok.descend a.h.g a.z) (Fin.castAdd a.z.next.graph.H (num u))
    (portTable a.q.geometry.x (num u) (fun e=>σ e.val))=oldTable a.F a.O a.q.g
      (num.symm (num u)) _
  rw [port_table,old_value,num.symm_apply_apply]
  cases u with
  | inl v=>
    exact congrArg (value a.h a.q.z.node a.hist a.ok (Fin.castAdd a.q.s.H v.val))
      (Placed.row_ports a.q a.L a.H σ v).symm
  | inr w=>
    exact congrArg (value a.h a.q.z.node a.hist a.ok (Fin.natAdd a.q.s.V w.val))
      (Placed.col_ports a.q a.L a.H σ w).symm

theorem Link.child (a:Link):
    contraction a.site.network=contraction (attach a.F a.O a.q.g a.post a.localized):=by
  let q:=a.q
  refine Eq.trans ?_ (child_value q.s.x q.s.y a.L a.H (placement q.s.tag) (unique q.s.tag)
    (Placed.syms q.s q.d) q.r q.c (fun i=>(port_labels q.s.tag i q.d).1)
    (fun i=>(port_labels q.s.tag i q.d).2) q.g a.post a.localized)
  unfold contraction
  apply Finset.sum_congr (by ext;simp)
  intro σ _
  apply congrArg₂ (·*·)
  · exact Finset.prod_congr (by ext;simp) (fun v _=>a.left v σ)
  · exact Finset.prod_congr (by ext;simp) (fun p _=>a.right p σ)

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.Link.child
