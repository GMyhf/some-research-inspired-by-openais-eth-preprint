import Paper7.DNNFOriginalPublicProjectionProgram

/-! Hiding and optional removal of nonlive nodes preserve the projected
relation and decomposability for every source. Unique witnesses enter
only the proof of determinism for the live-pruned output. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open DefinitionalCNF BitStream OrdinaryScan OrdinaryFile.Writer

theorem selected_truth {V W : Type} [DecidableEq V] [DecidableEq W] (D : DAG (V⊕W) g) (b : Bool) (hd:D.Decomp):
    let G:=OrdinaryFile.Writer.selected b D
    G.Decomp ∧ ∀x,G.sem x G.root↔∃y:W→Bool,D.sem (Sum.elim x y) D.root:=by
  cases b with
  | false=>exact ⟨D.project_decomp hd,fun x=>D.project_sem hd _ x⟩
  | true=>
    classical
    have mask:projected D=D.project.mask D.Live:=by
      unfold projected projectWith DAG.mask
      congr 1;funext i
      by_cases h:D.Live i
      · simp [h,(mark_correct D hd i).2 h]
      · simp [h,show ¬(mark D).flags[i.val]=true from fun yes=>h ((mark_correct D hd i).1 yes)]
    change (projected D).Decomp ∧ ∀x,(projected D).sem x (projected D).root↔_
    rw [mask]
    refine ⟨D.project.mask_decomp (D.project_decomp hd) _,?_⟩
    intro x
    rw [←D.mask_project D.Live]
    apply ((D.mask D.Live).project_sem (D.mask_decomp hd _) D.root x).trans
    exact exists_congr fun y=>⟨D.mask_sem_le _ _ _,D.live_sem D.root _ (.here _)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.selected_truth
