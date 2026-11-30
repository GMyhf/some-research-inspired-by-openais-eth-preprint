import Paper7.NativeDfsOriginMetadata
import Paper7.NativeDfsPostedCreation
/-! A leaf query reads its unique birth record from the directory.
For initial vertices the queried spin word is realized by an original
edge assignment. For created vertices it has exactly its birth arity. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsLeaf.RingFiles NativeDfsLeaf.LocalCall
open NativeDfsLagrange.Original PermissionModulusSchedule NativeDfsNetwork.PortWords
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Read where
  h:Direct.Problem
  r:Rooted
  history:Trace h.g r.node
  consistent:Consistent h.g r.node history
  spin:Fin r.node.graph.E→Bool
  vertex:Fin (r.node.graph.V+r.node.graph.H)

abbrev Read.o (v:Read):=v.r.node.origin v.vertex.val
abbrev Read.site (v:Read):=v.history.site v.o.1
abbrev Read.q (v:Read):Query:=⟨v.r.geom,v.spin,v.vertex⟩
abbrev Read.bs (v:Read):=v.q.ports
abbrev Read.owner (v:Read):=address v.r v.history v.spin v.vertex

theorem Read.fits (v:Read):(v.site.stamp v.h.g).Fits v.r.node:=
  v.consistent.data _ (v.history.atVertex v.vertex).1
theorem Read.valid (v:Read):v.o.2<v.site.limit v.h.g:=(v.history.atVertex v.vertex).2.1
theorem Read.count (v:Read):v.bs.length=v.site.arity v.h.g v.o.2:=
  (query_length v.q).trans (v.consistent.arity v.vertex)

def Read.rootID (v:Read) (raw:v.site=.original):Fin (v.h.g.V+v.h.g.H):=
  ⟨v.o.2,by have h:=v.valid;rw [raw] at h;exact h⟩
def Read.packet (v:Read) (z:Ticket) (raw:v.site=.packet z):Birth:=
  ⟨z,⟨v.o.2,by have h:=v.valid;rw [raw] at h;exact h⟩⟩
theorem Read.port_count (v:Read) (z:Ticket) (raw:v.site=.packet z):
    v.bs.length=(v.packet z raw).ports.length:=by
  have h:=v.count;rw [raw] at h
  exact h.trans (count_at z.q.geometry.y (v.packet z raw).p)
theorem Read.original_spin (v:Read) (raw:v.site=.original):
    ∃σ:Fin v.h.g.E→Bool,(Query.mk v.h.geom σ (v.rootID raw)).ports=v.bs:=by
  apply realizes v.h.geom (v.rootID raw) v.bs
  have h:=v.count;rw [raw] at h;exact h

def Read.rootJob (v:Read) (raw:v.site=.original):RootEntry:=
  let g:=v.h.g
  let f:=v.fits
  ⟨PermissionModulusLift.lifted g.s,PermissionModulusLift.monic g.s,n0 g.s,real_degree g.s,g.p,v.r.node.p,g.ell,
   by rw [raw] at f;exact f.precision,g.descriptor,CircuitEncoding.Code.field g.width v.o.2,v.bs,v.h.entry (v.rootID raw) v.bs⟩

def Read.rootLookup (v:Read) (raw:v.site=.original):Lookup where
  site:=Sum.inl (v.rootJob raw)
  owner:=v.owner
  key:=by change v.site.bytes v.h.g=v.h.g.head;rw [raw];rfl
  live:=by
    have f:=v.fits;rw [raw] at f
    change Files.pair (tally v.r.node.p) (Files.pair (tally v.r.node.ell) (tally (degree v.r.node.scale)))=
      Files.pair (tally v.r.node.p) (Files.pair (tally v.h.g.ell) (tally (n0 v.h.g.s+1)))
    rw [←f.ell,←f.scale,dim];rfl
  name:=by
    have f:=v.fits;rw [raw] at f
    exact congrArg (fun a=>CircuitEncoding.Code.field a v.o.2) f.width.symm
  spins:=rfl

theorem Read.packet_width (v:Read) (z:Ticket) (raw:v.site=.packet z):z.w≤v.r.node.p:=by
  have f:=v.fits;rw [raw] at f;exact f.precision

def Read.packetLookup (v:Read) (z:Ticket) (raw:v.site=.packet z):Lookup where
  site:=Sum.inr ((v.packet z raw).meta v.bs v.r.node.p (v.packet_width z raw))
  owner:=v.owner
  key:=by
    change v.site.bytes v.h.g=true::((v.packet z raw).meta v.bs v.r.node.p (v.packet_width z raw)).metadata.record
    rw [(v.packet z raw).record];exact congrArg (Site.bytes v.h.g) raw
  live:=by
    have f:=v.fits;rw [raw] at f
    change Files.pair (tally v.r.node.p) (Files.pair (tally v.r.node.ell) (tally (degree v.r.node.scale)))=
      Files.pair (tally v.r.node.p) (Files.pair (tally z.visit.ell) (tally (n0 z.q.s.scale+1)))
    rw [←f.ell,←f.scale,dim];rfl
  name:=by
    have f:=v.fits;rw [raw] at f
    exact congrArg (fun a=>CircuitEncoding.Code.field a v.o.2) f.width.symm
  spins:=rfl

theorem Read.original_run (v:Read) (raw:v.site=.original) {D:Decider} {d:Fin D.k} {T W:ℕ}
    (valid:v.h.valid D d T W):∃t≤T,FileCall.Returns D d (Fields.word (v.rootJob raw).metadata.request)
      (Fields.word (v.rootJob raw).answer) t W:=by
  obtain ⟨σ,same⟩:=v.original_spin raw
  have h:=valid σ (v.rootID raw)
  dsimp only at h
  rw [same] at h
  exact h

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.Read.original_run
#print axioms Paper7.NativeDfsActive.History.Read.packetLookup
