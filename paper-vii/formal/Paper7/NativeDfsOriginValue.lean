import Paper7.NativeDfsOriginReader
import Paper7.NativeDfsOriginRingWords
/-! Read a current graph's immutable integral tensor from the indexed
birth frame. The tensor exists as a function of the port word; frames
for earlier generations can coexist in the same physical archive. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsLeaf.RingFiles NativeDfsLeaf.LocalCall
open NativeDfsLagrange.Original PermissionModulusSchedule PermissionJetRingRegisters

abbrev Integral (s ell:ℕ):=NativeOrder.Coeff (PermissionModulusLift.lifted s) ell
def transport {s e s' e':ℕ} (hs:s=s') (he:e=e') (x:Integral s e):Integral s' e':=hs ▸ he ▸ x

theorem transport_block {s e s' e':ℕ} (hs:s=s') (he:e=e') (x:Integral s e) (w:ℕ):
    block s' w e' (Placed.reduceAt _ w e' (transport hs he x))=
      block s w e (Placed.reduceAt _ w e x):=by
  cases hs;cases he;rfl

def Site.value (h:Direct.Problem) (o:Site) (id:ℕ) (valid:id<o.limit h.g) (bits:Word):
    Integral (o.stamp h.g).scale (o.stamp h.g).ell:=
  match o with
  | .original=>Placed.rootIntegral _ h.g.ell (h.entry ⟨id,valid⟩ bits)
  | .packet z=>
    let b:Birth:=⟨z,⟨id,valid⟩⟩
    Placed.birthIntegral _ (PermissionModulusLift.monic z.q.s.scale) (real_degree z.q.s.scale) ((b.create bits).entry)

def value (h:Direct.Problem) (n:Node) (archive:Trace h.g n) (ok:Consistent h.g n archive)
    (i:Fin (n.graph.V+n.graph.H)) (bits:Word):Integral n.scale n.ell:=
  let name:=n.origin i.val
  let extent:=archive.atVertex i
  let data:=ok.data name.1 extent.1
  transport data.scale data.ell ((archive.site name.1).value h name.2 extent.2.1 bits)

abbrev Read.tensor (v:Read):=value v.h v.r.node v.history v.consistent v.vertex v.bs
abbrev Read.display (v:Read):=block v.r.node.scale v.r.node.p v.r.node.ell
  (Placed.reduceAt _ v.r.node.p v.r.node.ell v.tensor)

theorem Read.natural (v:Read):v.display=block (v.site.stamp v.h.g).scale v.r.node.p (v.site.stamp v.h.g).ell
    (Placed.reduceAt _ v.r.node.p _ (v.site.value v.h v.o.2 v.valid v.bs)):=
  transport_block v.fits.scale v.fits.ell _ _

theorem Site.root_block (h:Direct.Problem) (o:Site) (id:ℕ) (valid:id<o.limit h.g) (bits:Word) (w:ℕ) (raw:o=.original):
    block (o.stamp h.g).scale w (o.stamp h.g).ell (Placed.reduceAt _ w _ (o.value h id valid bits))=
      block h.g.s w h.g.ell (RootWord.lift _ w h.g.ell (h.entry ⟨id,by subst o;exact valid⟩ bits)):=by
  subst o
  exact congrArg (block h.g.s w h.g.ell) (Placed.root_reduced _ w h.g.ell _)

theorem Site.packet_block (h:Direct.Problem) (o:Site) (id:ℕ) (valid:id<o.limit h.g) (bits:Word) (w:ℕ)
    (z:Ticket) (raw:o=.packet z):
    block (o.stamp h.g).scale w (o.stamp h.g).ell (Placed.reduceAt _ w _ (o.value h id valid bits))=
      let b:Birth:=⟨z,⟨id,by subst o;exact valid⟩⟩
      block z.q.s.scale w z.visit.ell (FrozenInput.canonical _ (PermissionModulusLift.monic z.q.s.scale)
        (real_degree z.q.s.scale) w ((b.create bits).entry)):=by
  subst o
  exact congrArg (block z.q.s.scale w z.visit.ell) (Placed.birth_reduced _ _ (real_degree z.q.s.scale) w _)

theorem Read.root_value (v:Read) (raw:v.site=.original):result (v.rootLookup raw).site=v.display:=by
  rw [v.natural,Site.root_block v.h v.site v.o.2 v.valid v.bs v.r.node.p raw,block,dim]
  rfl

theorem Read.packet_value (v:Read) (z:Ticket) (raw:v.site=.packet z):result (v.packetLookup z raw).site=v.display:=by
  rw [v.natural,Site.packet_block v.h v.site v.o.2 v.valid v.bs v.r.node.p z raw]
  dsimp only
  rw [block,dim]
  rfl

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.Read.root_value
#print axioms Paper7.NativeDfsActive.History.Read.packet_value
