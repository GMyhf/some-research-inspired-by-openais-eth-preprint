import Paper7.NativeDfsExtensionValue
import Paper7.NativeDfsArchiveRecurrence
/-! Saved tensor tables obey the original child recurrence on every actual
port word. The unchanged side reads its original vertex's creation record.
Each new packet reads the integral representative fixed by this ticket. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsNetwork
open NativeDfsNetwork.Directory NativeDfsNetwork.Directory.Creation NativePhysicalSlots.Packing

theorem Input.old_entry (h : Input g) (t : NativeDfsActive.Ticket) (prev : Trace g t.q.z.node)
    (v : Fin (childV t.q.r t.q.c t.q.g)) (bits : Files.Word) :
    h.value t.next (History.next g t prev) (Fin.castAdd t.next.graph.H v) bits=
      h.value t.q.z.node prev (parentID t.q.r t.q.c t.q.g ((oldNumber t.q.r t.q.c t.q.g).symm v)) bits := by
  let q:=t.q
  let at_:=parentID q.r q.c q.g ((oldNumber q.r q.c q.g).symm v)
  let ref_:=q.z.origins at_.val
  have eqn:q.origins v.val=ref_:=old_ref q v
  have earlier:ref_.1≤q.s.depth:=(prev.atVertex at_).1
  apply h.same_value
  · change setAt prev.site (q.s.depth+1) (.packet t) (q.origins v.val).1=prev.site ref_.1
    rw [eqn,setAt,if_neg (by omega)]
  · exact congrArg Prod.snd eqn

theorem Input.new_entry (h : Input g) (t : NativeDfsActive.Ticket) (prev : Trace g t.q.z.node)
    (fit : t.visit.ordinal<2^h.profile.e) (v : Fin t.names) (bits : Files.Word) :
    h.value t.next (History.next g t prev) (Fin.natAdd t.next.graph.V v) bits=
      Placed.birthIntegral h.profile.f h.profile.monic h.profile.deg
        (((⟨⟨h.profile,t,fit⟩,v⟩ : Packet).create bits).entry) := by
  let q:=t.q;let n:=childV q.r q.c q.g
  have eqn:q.origins (n+v.val)=(q.s.depth+1,v.val):=by
    rw [new_ref q _ (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  let id:=Fin.natAdd t.next.graph.V v
  let rec_:=History.next g t prev
  let old_:=t.next.origin id.val
  have same:rec_.site old_.1=.packet t:=by
    change setAt prev.site (q.s.depth+1) (.packet t) (q.origins (n+v.val)).1=.packet t
    rw [eqn,setAt,if_pos rfl]
  have src:=h.same_value bits (rec_.atVertex id).2.1 v.isLt same (congrArg Prod.snd eqn)
  exact src.trans (dif_pos fit)

end Paper7.NativeDfsExtension
