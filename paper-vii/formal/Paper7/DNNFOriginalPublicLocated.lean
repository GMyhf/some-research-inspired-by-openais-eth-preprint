import Paper7.DNNFOriginalPublicClauseOrdinal

/-! The flag emitted at the first covering ordinal has exactly the
vertex returned by the existing original CNF routing algorithm. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open OrdinarySource DefinitionalCNF WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter BagScan OrdinaryFile.Writer

def earliest (s : Shape (Fin m)) (p : s.asTree.Vertex→Bool) (i : Fin (paths s).length):=
  p (vertex s i)=true ∧ ∀j : Fin (paths s).length,j.val < i.val → p (vertex s j)=false

theorem leaf_length (s : Shape (Fin m)) : (leaves s).length=(paths s).length:=by
  simpa only [leaves,List.length_map] using congrArg List.length (physical_order s)

theorem first_iff (s : Shape (Fin m)) (p : s.asTree.Vertex→Bool) (z : s.asTree.Vertex) :
    (leaves s).find? p=some z ↔ ∃i,earliest s p i ∧ vertex s i=z:=by
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨good,j,hj,eq,no⟩
    let i : Fin (paths s).length:=⟨j,(leaf_length s) ▸ hj⟩
    have yes : vertex s i=z:=eq
    refine ⟨i,⟨yes ▸ good,?_⟩,yes⟩
    intro u hu
    have skipped:=no u.val hu
    change (!p (vertex s u))=true at skipped
    simpa using skipped
  · rintro ⟨i,⟨yes,first_⟩,eq⟩
    refine ⟨eq ▸ yes,i.val,(leaf_length s).symm ▸ i.isLt,eq,?_⟩
    intro j hj;let u : Fin (paths s).length:=⟨j,hj.trans i.isLt⟩
    change (!p (vertex s u))=true
    simpa using first_ u hj

theorem earlier_unique (s : Shape (Fin m)) (p : s.asTree.Vertex→Bool) (i j : Fin (paths s).length)
    (hi : earliest s p i) (hj : earliest s p j) : i=j:=by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with l|e|g
  · have bad: true=false:=hi.1.symm.trans (hj.2 i l);contradiction
  · exact e
  · have bad: true=false:=hj.1.symm.trans (hi.2 j g);contradiction

theorem original_owner {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (r : Fin F.length)
    (conn : s.asTree.connected) (primal : s.asTree.primal F) :
    ∃i : Fin (paths s).length,
      earliest s (Tree.contains s.asTree (clauseVars (F.get r))) i ∧ vertex s i=s.asTree.locate (clauseVars (F.get r)) ∧
      ∀j,earliest s (Tree.contains s.asTree (clauseVars (F.get r))) j→j=i:=by
  have known:=Tree.first_owner s.asTree (clauseVars (F.get r)) conn (primal _ (List.get_mem ..))
  obtain ⟨i,h,where_⟩:=(first_iff s _ _).mp known
  exact ⟨i,h,where_,fun j hj=>earlier_unique s _ j i hj h⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.original_owner
