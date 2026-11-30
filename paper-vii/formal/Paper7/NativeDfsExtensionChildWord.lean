import Paper7.NativeDfsExtensionLink
/-! Reducing one physically attached child at its own precision gives exactly
the sampled packet factor for this original address and this retained probe. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsActive NativeDfsActive.History NativeDfsNetwork NativeNetwork NativeDfsLagrange.Original
open NativePackets NativeTiles SelectedRows NativeWords NativeOrder
abbrev Link.π (a:Link):=NativeWords.reduce a.ring a.z.w
def Link.argument (a:Link):a.ring:=NativeDfsProbe.Integral.liftPoint a.field.f 1 a.field.e a.z.visit.ordinal
theorem Link.arg_eq (a:Link):a.π a.argument=a.ticket.arg.arg:=by
  let e:=NativeWordJet.equiv (AdjoinRoot a.field.f) a.z.w 1
  apply e.injective
  change e (a.π a.argument)=e (e.symm a.ticket.arg.node)
  rw [e.apply_symm_apply]
  exact Placed.probe_value a.field.f a.z.w 1 a.field.e a.z.visit.ordinal a.ticket.within_
theorem Link.posted_word (a:Link) (p:Fin a.z.names) (x:Bits a.O.tiles a.q.g):
    a.π (a.post p x)=SelectedPacket.entry a.O.tiles a.z.S a.q.d.isLt a.q.at_.point.val
      (a.π a.argument) a.z.beta p a.q.g (packetBits a.O.tiles a.q.g x p):=by
  rw [a.arg_eq]
  exact a.order.represents a.z.w _
theorem Link.packet_word (a:Link):
    a.π (contraction a.child)=SelectedPacket.value a.O.tiles a.z.S a.q.d.isLt a.q.at_.point.val
      (a.π a.argument) (Placed.retained a.F a.q.at_.point a.O a.π) a.z.beta a.q.g:=by
  rw [a.attached]
  exact History.mapped_attachment a.F a.O a.z.S a.q.d.isLt a.q.at_.point.val (a.π a.argument) a.z.beta a.q.g a.π
    a.post a.localized a.posted_word
end Paper7.NativeDfsExtension
