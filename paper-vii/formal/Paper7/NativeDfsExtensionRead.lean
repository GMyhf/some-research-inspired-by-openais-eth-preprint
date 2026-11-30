import Paper7.NativeDfsExtensionFrame
import Paper7.NativeDfsExtensionArchive

/-! A true leaf request obtains the frame at its registered depth and
vertex. All previously created frames preserve their geometric address
and their width of creation throughout further descents. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf.OwnerFile
open NativeDfsLeaf.LocalCall NativeDfsNetwork NativeDfsNetwork.PortWords
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints

structure Access where
  site : History.Read
  input : Input site.h.g
  compatible : site.r.node.scale=site.h.g.s
  positive : 0<site.r.node.p

def Access.frame (a : Access) := a.input.frame a.site.r a.site.history a.positive
def Access.query (a : Access) : Query := ⟨a.frame.graph,a.site.spin,a.site.vertex⟩
def Access.owner (a : Access) : Archive.Address :=
  {(a.site.owner) with work:=a.frame.work,frame:=fun j=>a.input.record (a.site.history.site j)}
theorem Access.address (a : Access) : a.owner.source=a.query.word := by
  let node:=a.site.r.node
  change Files.pair a.frame.medium
      ((CircuitEncoding.Code.field node.B a.site.o.1++CircuitEncoding.Code.field node.B a.site.o.2)++a.site.bs)=_
  rw [a.site.r.width]
  rfl

def Access.root (a : Access) (raw : a.site.site=.original) : CreatedEntry :=
  let g:=a.site.h.g
  fullBirth a.input.profile g.p a.site.r.node.p (by have h:=a.site.fits;rw [raw] at h;exact h.precision)
    g.descriptor (CircuitEncoding.Code.field g.width a.site.o.2) a.site.bs
    (a.input.native (a.site.rootID raw) a.site.bs)
def Access.rootLookup (a : Access) (raw : a.site.site=.original) : Local.Lookup where
  site := Sum.inl (a.root raw)
  owner := a.owner
  key := by change a.input.record a.site.site=a.site.h.g.head;rw [raw];rfl
  live := rfl
  name := by
    have fit:=a.site.fits
    rw [raw] at fit
    exact congrArg (fun B=>CircuitEncoding.Code.field B a.site.o.2) fit.width.symm
  spins := rfl

def Access.packet (a : Access) (t : NativeDfsActive.Ticket) (raw : a.site.site=.packet t) : Packet :=
  let sc : t.q.s.scale=a.site.h.g.s := by
    have fit:=a.site.fits
    rw [raw] at fit
    exact fit.scale.trans a.compatible
  ⟨⟨a.input.profile,t,a.input.room t sc⟩,(a.site.packet t raw).p⟩

def Access.packetLookup (a : Access) (t : NativeDfsActive.Ticket) (raw : a.site.site=.packet t) : Local.Lookup where
  site := Sum.inr ((a.packet t raw).frozen a.site.bs a.site.r.node.p (a.site.packet_width t raw))
  owner := a.owner
  key := by
    change a.input.record a.site.site=true::(Files.pair (tally t.w) ((a.packet t raw).ticket).descriptor)
    have fit : t.visit.ordinal<2^a.input.profile.e := (a.packet t raw).ticket.within_
    rw [raw,Input.record,dif_pos fit]
    rfl
  live := rfl
  name := by
    have fit:=a.site.fits
    rw [raw] at fit
    exact congrArg (fun B=>CircuitEncoding.Code.field B a.site.o.2) fit.width.symm
  spins := rfl

def Access.seen (a : Access) := match eqn:a.site.site with
  | .original=>a.rootLookup eqn
  | .packet t=>a.packetLookup t eqn
def Access.traffic (a : Access) := a.site.traffic

theorem Access.seen_file (a : Access) : a.seen.source=a.query.word := by
  unfold Access.seen
  split <;>exact a.address

end Paper7.NativeDfsExtension
