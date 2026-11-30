import Paper7.NativeDfsOriginArity
import Paper7.NativeDfsFrameEnvelope
/-! Prove the complete precision and incident-arity invariant of
each live directory. Earlier records retain their birth precision
even after arbitrarily many actual child descents. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsNetwork NativeDfsNetwork.PortWords NativeDfsNetwork.Directory NativeDfsNetwork.Directory.Creation
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile NativePhysicalSlots.Packing

structure Stamp where
  scale:ℕ
  ell:ℕ
  width:ℕ
  precision:ℕ
def Site.stamp (g:OriginalGraph):Site→Stamp
  | .original=>⟨g.s,g.ell,g.width,g.p⟩
  | .packet z=>⟨z.q.s.scale,z.visit.ell,z.q.z.B,z.w⟩
structure Stamp.Fits (s:Stamp) (n:Node):Prop where
  scale:s.scale=n.scale
  ell:s.ell=n.ell
  width:s.width=n.B
  precision:s.precision≤n.p
structure Consistent (g:OriginalGraph) (n:Node) (h:Trace g n):Prop where
  data:∀j≤n.depth,((h.site j).stamp g).Fits n
  arity:∀i:Fin (n.graph.V+n.graph.H),let o:=n.origin i.val
    History.arity n.graph.x n.graph.y i.val=(h.site o.1).arity g o.2

theorem Consistent.root (g:OriginalGraph):Consistent g g.start.node (initial g):=
  ⟨fun _ _=>⟨rfl,rfl,rfl,le_rfl⟩,fun _=>rfl⟩

theorem Consistent.descend (g:OriginalGraph) (z:Ticket) {h:Trace g z.q.z.node} (old:Consistent g z.q.z.node h):
    Consistent g z.next (next g z h):=by
  let q:=z.q
  have rise:q.z.p≤z.next.p:=z.nominal ▸ Nat.le_add_right ..
  constructor
  · intro j reached
    change (Site.stamp g (setAt h.site (q.s.depth+1) (.packet z) j)).Fits z.next
    by_cases last_:j=q.s.depth+1
    · rw [setAt,if_pos last_];exact ⟨rfl,rfl,rfl,le_rfl⟩
    · change j≤q.s.depth+1 at reached
      rw [setAt,if_neg last_]
      obtain ⟨s,l,B,p⟩:=old.data j (show j≤q.s.depth by omega)
      exact ⟨s,l,B,p.trans rise⟩
  · intro i
    let n:=childV q.r q.c q.g
    change History.arity q.geometry.x q.geometry.y i.val=(setAt h.site (q.s.depth+1) (.packet z) (q.origins i.val).1).arity g (q.origins i.val).2
    by_cases prior:i.val<n
    · let v:=parentID q.r q.c q.g ((oldNumber q.r q.c q.g).symm ⟨i.val,prior⟩)
      have eq:q.origins i.val=q.z.origins v.val:=old_ref q ⟨i.val,prior⟩
      have d:(q.z.origins v.val).1≤q.s.depth:=(h.atVertex v).1
      rw [eq,setAt,if_neg (show (q.z.origins v.val).1≠q.s.depth+1 by omega)]
      exact (inherited_count q ⟨i.val,prior⟩).trans (old.arity v)
    · rw [new_ref q _ (Nat.le_of_not_gt prior),setAt,if_pos rfl]
      change History.arity q.geometry.x q.geometry.y i.val=portCount q.geometry.y (i.val-n)
      rw [History.arity,if_neg (show ¬i.val<q.geometry.V from prior)];rfl

def address {g:OriginalGraph} (r:Rooted) (h:Trace g r.node) (σ:Fin r.node.graph.E→Bool)
    (i:Fin (r.node.graph.V+r.node.graph.H)):Archive.Address:=
  let o:=r.node.origin i.val
  ⟨r.node.B,r.node.depth+1,o.1,o.2,Nat.lt_succ_of_le (h.atVertex i).1,h.depthBound,
   fun j=>(h.site j).bytes g,r.work,(Query.mk r.geom σ i).ports⟩

theorem address_file {g:OriginalGraph} (r:Rooted) (h:Trace g r.node) (σ:Fin r.node.graph.E→Bool)
    (i:Fin (r.node.graph.V+r.node.graph.H)):(address r h σ i).source=(Query.mk r.geom σ i).word:=by
  let o:=r.node.origin i.val;let bs:=(Query.mk r.geom σ i).ports
  change Files.pair (Files.pair r.work (Files.pair (tally r.node.B) (Archive.book (Archive.frames r.node.B (r.node.depth+1) (fun j=>(h.site j).bytes g)))))
      ((CircuitEncoding.Code.field r.node.B o.1++CircuitEncoding.Code.field r.node.B o.2)++bs)=
    Files.pair (Files.pair r.work (Files.pair (tally r.node.B) r.node.book))
      ((CircuitEncoding.Code.field (originWidth r.rootV r.rootE) o.1++CircuitEncoding.Code.field (originWidth r.rootV r.rootE) o.2)++bs)
  rw [←h.media,←r.width]

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.Consistent.descend
#print axioms Paper7.NativeDfsActive.History.address_file
