import Paper7.CircuitBlocksDeployedRows
/-! Transport the original ordered incidence degree through the actual
combined-graph numeric encoding, including parallel subdivided edges. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Source Monomial.SourceGraph NativeDfsNetwork.BareGraph

theorem numbered_fiber {A B:Type} [Fintype A] [Fintype B] [DecidableEq B] (f:A→B) (e:A≃Fin n) (v:B≃Fin h) (j:B):
    freq (fun i=>v (f (e.symm i))) (v j).val=Fintype.card {i:A//f i=j}:=by
  classical
  rw [←fiber]
  let h:{i:Fin n//v (f (e.symm i))=v j}≃{i:A//f i=j}:=
    { toFun:=fun i=>⟨e.symm i.val,v.injective i.property⟩
      invFun:=fun i=>⟨e i.val,by rw [e.symm_apply_apply,i.property]⟩
      left_inv:=fun i=>Subtype.ext (e.apply_symm_apply _)
      right_inv:=fun i=>Subtype.ext (e.symm_apply_apply _) }
  exact Fintype.card_congr h

theorem graph_degrees (x:Partition):x.M≤4*x.I ∧ degree x.data≤max (maxPorts x.O x.P) 3:=by
  let C:=chain x.O x.P;let edge:=edgeId x.O x.P;let lhs:=vertexId x.O x.P;let rhs:=wireId x.O x.P
  obtain ⟨_,hl,hr⟩:=physical_geometry x.O x.P
  refine ⟨edge_count ..,max_le (by omega) (max_le ?_ ?_)⟩
  · apply Finset.sup_le;intro i _;obtain ⟨v,rfl⟩:=lhs.surjective i
    exact (numbered_fiber C.endpoint edge lhs v).le.trans (hl v)
  · apply Finset.sup_le;intro i _;obtain ⟨v,rfl⟩:=rhs.surjective i
    exact (numbered_fiber Prod.fst edge rhs v).le.trans (hr v)

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.graph_degrees
