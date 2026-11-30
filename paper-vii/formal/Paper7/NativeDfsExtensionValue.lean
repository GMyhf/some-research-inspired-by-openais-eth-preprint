import Paper7.NativeDfsExtensionRead

/-! Indexed archive values denote the fixed lifts made at birth. These
equalities identify raw callbacks with the semantic tensor on the current
physical network. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

abbrev Access.tensor (a : Access) := a.input.value a.site.r.node a.site.history a.site.vertex a.site.bs
def Access.display (a : Access) := data a.input.profile.toProfile
  (Placed.reduceAt a.input.profile.f a.site.r.node.p 1 a.tensor)

theorem Input.same_value (h : Input g) (b : Files.Word) {s t : Site} {i j : ℕ}
    (hi : i<s.limit g) (hj : j<t.limit g) (same : s=t) (name : i=j) :
    h.localValue s i hi b=h.localValue t j hj b := by cases same;cases name;rfl

theorem Access.root_value (a : Access) (raw : a.site.site=.original) : a.display=(a.root raw).result := by
  have old := a.input.same_value a.site.bs a.site.valid (a.site.rootID raw).isLt raw rfl
  change a.tensor=Placed.birthIntegral a.input.profile.f a.input.profile.monic a.input.profile.deg
    (a.input.native (a.site.rootID raw) a.site.bs) at old
  rw [Access.display,old,Placed.birth_reduced]
  rfl

theorem Access.packet_value (a : Access) (t : NativeDfsActive.Ticket) (raw : a.site.site=.packet t) :
    a.display=((a.packet t raw).frozen a.site.bs a.site.r.node.p (a.site.packet_width t raw)).result := by
  let b:=a.packet t raw
  have eqn:=a.input.same_value a.site.bs a.site.valid b.p.isLt raw rfl
  change a.tensor=(if k:t.visit.ordinal<2^a.input.profile.e then _ else _) at eqn
  have fit : t.visit.ordinal<2^a.input.profile.e := b.ticket.within_
  rw [dif_pos fit] at eqn
  rw [Access.display,eqn,Placed.birth_reduced]
  rfl

theorem Access.seen_value (a : Access) : Local.result a.seen.site=a.display := by
  unfold Access.seen
  split
  next raw=>exact (a.root_value raw).symm
  next t raw=>exact (a.packet_value t raw).symm

theorem Access.original_call (a : Access) (raw : a.site.site=.original) {D : Decider} {d : Fin D.k} {T W : ℕ}
    (valid : a.input.valid D d T W) :
    ∃t≤T,FileCall.Returns D d (Fields.word (a.root raw).metadata.request) (Fields.word (a.root raw).answer) t W := by
  obtain ⟨σ,eqn⟩:=a.site.original_spin raw
  have run_:=valid σ (a.site.rootID raw)
  dsimp only at run_
  rw [eqn] at run_
  exact run_

end Paper7.NativeDfsExtension
