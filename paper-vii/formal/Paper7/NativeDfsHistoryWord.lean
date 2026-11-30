import Paper7.NativeDfsHistoryChild
import Paper7.NativeDfsPhysicalOrdinate
/-! Reducing the immutable archived tensors at creation precision
gives the finite packet value at this exact probe and its listed address. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsNetwork NativeNetwork NativeDfsNetwork.PacketPorts NativeDfsLagrange.Original
open NativePackets NativeTiles SelectedRows NativeWords NativeOrder PermissionModulusSchedule

abbrev Link.π (a:Link):=NativeWords.reduce a.ring a.z.w
def Link.argument (a:Link):a.ring:=NativeDfsProbe.Integral.liftPoint
  (PermissionModulusLift.lifted a.q.s.scale) a.z.visit.ell (degree a.q.s.scale) a.z.visit.ordinal

theorem Link.arg_eq (a:Link):a.π a.argument=a.z.arg.arg:=by
  let f:=PermissionModulusLift.lifted a.q.s.scale
  let e:=NativeWordJet.equiv (AdjoinRoot f) a.z.w a.z.visit.ell
  apply e.injective
  change e (a.π a.argument)=e (e.symm a.z.arg.node)
  rw [e.apply_symm_apply]
  change Placed.reduceAt f a.z.w a.z.visit.ell a.argument=NativeDfsProbe.node f (n0 a.q.s.scale+1) a.z.w a.z.visit.ell a.z.visit.ordinal
  rw [←dim a.q.s.scale]
  exact Placed.probe_value f a.z.w a.z.visit.ell (degree a.q.s.scale) a.z.visit.ordinal a.z.arg.fits

theorem Link.posted_word (a:Link) (p:Fin a.z.names) (x:Bits a.O.tiles a.q.g):
    a.π (a.post p x)=SelectedPacket.entry a.O.tiles a.z.S a.q.d.isLt a.q.at_.point.val
      (a.π a.argument) a.z.beta p a.q.g (packetBits a.O.tiles a.q.g x p):=by
  rw [a.arg_eq]
  exact a.D.represents a.z.w _

theorem mapped_attachment {S R:Type} [CommRing S] [CommRing R] {N:Net S} {a B d K:ℕ}
    (F:Packing N a B) (O:Ownership F d 64) (s:ModeLabels.Symbols B 64) (hd:d<a)
    (t:FinitePrecision.Word (a+1)) (x:R) (β:Address s d K) (g:Fin 64) (π:S→+*R)
    (T:Fin B→Bits O.tiles g→S) (local_:PacketLocal F O g T)
    (rep:∀p z,π (T p z)=SelectedPacket.entry O.tiles s hd t x β p g (packetBits O.tiles g z p)):
    π (contraction (attach F O g T local_))=SelectedPacket.value O.tiles s hd t x
      (inherited O.tiles (fun i v=>π (retainedRow F O i v)) (fun i v=>π (retainedCol F O i v))) β g:=by
  rw [attached_contraction]
  simp only [map_sum,map_mul,map_prod,inherited,rep,SelectedPacket.value]

theorem Link.packet_word (a:Link):
    a.π (contraction a.site.network)=SelectedPacket.value a.O.tiles a.z.S a.q.d.isLt a.q.at_.point.val
      (a.π a.argument) (Placed.retained a.F a.q.at_.point a.O a.π) a.z.beta a.q.g:=by
  rw [a.child]
  exact mapped_attachment a.F a.O a.z.S a.q.d.isLt a.q.at_.point.val (a.π a.argument) a.z.beta a.q.g a.π
    a.post a.localized a.posted_word

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.Link.packet_word
