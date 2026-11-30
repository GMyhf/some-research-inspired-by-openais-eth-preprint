import Paper7.NativeDfsOriginArity

/-! The exact original vertex request has polynomial length in the
unprepared original graph file. This includes its public descriptor,
combined binary vertex name and all source-order incidence bits. -/
namespace Paper7.NormalBarrier.OriginalRequest
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeDfsLeaf.OwnerFile
open CircuitLanguages CircuitLanguages.Preparation

theorem fits (g : OriginalGraph) (i : Fin (g.V+g.H)) : i.val<2^g.width := by
  have small:g.V+g.H≤g.width:=by change _≤7*(g.V+g.H)+24*g.E+1;omega
  exact i.isLt.trans (small.trans_lt Nat.lt_two_pow_self)

theorem port_size (q : Query) : q.ports.length≤q.g.E := by
  change (selected (!q.left) q.g.x q.g.y (q.localID (!q.left)) q.σ).length≤q.g.E
  rw [selected,List.length_map]
  simpa only [List.length_finRange] using
    List.length_filter_le (filter_ (!q.left) q.g.x q.g.y (q.localID (!q.left))) (List.finRange q.g.E)

def source (g : OriginalGraph) (i : Fin (g.V+g.H)) (bs : Word) : Word:=
  pair g.descriptor (pair (CircuitEncoding.Code.field g.width i.val) bs)

theorem length_ (g : OriginalGraph) (σ : Fin g.E→Bool) (i : Fin (g.V+g.H)) :
    (source g i (Query.mk g.start.geom σ i).ports).length+1≤100*(g.source.length+1) := by
  let n:=g.source.length
  have E:g.E≤n:=Direct.OriginalGraph.field_size g 0
  have V:g.V≤n:=Direct.OriginalGraph.field_size g 1
  have H:g.H≤n:=Direct.OriginalGraph.field_size g 2
  have desc:g.descriptor.length≤n:=by
    dsimp [n,OriginalGraph.source]
    simp only [Product.pair_size]
    omega
  have w:g.width≤38*n+1:=by change 7*(g.V+g.H)+24*g.E+1≤_;omega
  have bits: (Query.mk g.start.geom σ i).ports.length≤g.E:=port_size _
  simp only [source,Product.pair_size,CircuitEncoding.Code.field_length]
  change 2*g.descriptor.length+(2*g.width+(Query.mk g.start.geom σ i).ports.length+1)+1+1≤100*(n+1)
  omega

end Paper7.NormalBarrier.OriginalRequest
#print axioms Paper7.NormalBarrier.OriginalRequest.length_
