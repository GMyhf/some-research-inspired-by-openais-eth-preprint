import Paper7.NativeDfsLeafContraction
import Paper7.NativeDfsLeafOwnerParts
/-! For either half of the combined vertex namespace, the physical
query's spin suffix is the exact source-order word used by rowEntry. -/
namespace Paper7.NativeDfsLeaf.OwnerFile
open NativeDfsNetwork.PortWords

theorem combined_port {R:Type*} (g:Geometry) (value:Fin (g.V+g.H)→List Bool→R)
    (σ:Fin g.E→Bool) (i:Fin (g.V+g.H)):
    rowEntry g.x g.y (fun l=>value (Fin.castAdd g.H l)) (fun r=>value (Fin.natAdd g.V r)) σ i=
      value i (Query.ports ⟨g,σ,i⟩):=by
  refine Fin.addCases (fun l=>?_) (fun r=>?_) i
  · rw [rowEntry,Fin.addCases_left]
    simp [Query.ports,Query.spin,Query.localID,Query.left]
  · rw [rowEntry,Fin.addCases_right]
    simp [Query.ports,Query.spin,Query.localID,Query.left]
end Paper7.NativeDfsLeaf.OwnerFile
#print axioms Paper7.NativeDfsLeaf.OwnerFile.combined_port
