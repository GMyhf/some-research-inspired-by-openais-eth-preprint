import Paper7.DNNFOriginalPublicLocated

/-! Actual tree vertices correspond bijectively to their left-first
occurrences. The unique first-cover flag is equivalent to equality
with the original CNF's routed clause owner. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open OrdinarySource DefinitionalCNF WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter BagScan OrdinaryFile.Writer

theorem ordered_nodup (t : Tree V) : (Tree.ordered t).Nodup:=by
  induction t with
  | single b=>simp [Tree.ordered]
  | attach l r hl hr=>
    rw [Tree.ordered,List.nodup_append]
    exact ⟨hl.map Sum.inl_injective,hr.map Sum.inr_injective,by
      intro a ha b hb
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb
      simp⟩

theorem vertex_injective (s : Shape (Fin m)) : Function.Injective (vertex s):=by
  intro i j eq
  have inj : Function.Injective (leaves s).get:=List.nodup_iff_injective_get.mp (ordered_nodup s.asTree)
  unfold vertex at eq
  exact Fin.ext (congrArg (fun x : Fin (leaves s).length=>x.val) (inj eq))

theorem owner_equiv {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (r : Fin F.length)
    (conn : s.asTree.connected) (primal : s.asTree.primal F) (k : Fin (paths s).length) :
    earliest s (Tree.contains s.asTree (clauseVars (F.get r))) k ↔ vertex s k=s.asTree.locate (clauseVars (F.get r)):=by
  obtain ⟨i,first_,eq,only⟩:=original_owner s F r conn primal
  constructor
  · intro flag;rw [only k flag,eq]
  · intro same;have e:=vertex_injective s (same.trans eq.symm);exact e ▸ first_

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.owner_equiv
