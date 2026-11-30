import Paper7.DNNFOriginalPublicRawTiming
import Paper7.WordMultiTapeCounterSplit

/-! Replace an entire geometry-driven computation by a raw-file
computation. The grammar evidence proves what the parser discovers. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

theorem sequence_time (g : Scan.Item→Stmt Z k) {ps : List (Packet a)} (seq : Sequence m ps m')
    {s t : Store Z k} {n : ℕ} (work : Fold.Pass g s ((ps.map tag).map Scan.Item.token) n t) :
    ∃u,u≤n+(ps.flatMap original).length*(7*a+30) ∧
      Fold.Pass (program g) (running m 0 a s) ((ps.flatMap original).map .bit) u (running m' 0 a t):=by
  induction seq generalizing s n with
  | nil p=>
    cases work
    exact ⟨0,by simp,Fold.Pass.nil _⟩
  | @cons i p j ps l ev _ ih=>
    cases work with
    | @cons _ _ h middle _ v _ one rest=>
      obtain ⟨u,hu,first_⟩:=event_time g ev one
      obtain ⟨q,hq,more⟩:=ih rest
      obtain actual:=first_.join more
      rw [List.flatMap_cons,List.map_append]
      refine ⟨u+q,?_,actual⟩
      simp only [List.length_append,Nat.add_mul];omega

theorem header_time (g : Scan.Item→Stmt Z k) (i : Input) (j : Scan.Item) (a n : ℕ)
    (copy : program g i=Stmt.Placement.rename (localBank 4 k) (g j)) {s t : Store Z k} {u : ℕ}
    (work : Fold.Pass g s (List.replicate n j) u t) :
    Fold.Pass (program g) (running .tree 0 a s) (List.replicate n i) u (running .tree 0 a t):=by
  induction n generalizing s u with
  | zero=>cases work;exact .nil _
  | succ n ih=>
    rw [List.replicate_succ] at work ⊢
    cases work with
    | cons h q=>
      apply Fold.Pass.cons _ (ih q)
      rw [copy]
      exact local_run _ h

theorem file_time (g : Scan.Item→Stmt Z k) (a w : ℕ) (ps : List (Packet a)) (seq : Sequence .tree ps .done)
    {s t : Store Z k} {n : ℕ} (work : Fold.Pass g s (Scan.file a w (ps.map tag)) n t) :
    ∃u,u≤n+(ps.flatMap original).length*(7*a+30) ∧
      Fold.Pass (program g) (running .tree 0 a s) (file a w (ps.flatMap original)) u (running .done 0 a t):=by
  obtain ⟨mid,h,j,fee,heads_,body_⟩:=Fold.Pass.cut g (List.replicate a .digit++List.replicate w .slot) _ work
  obtain ⟨x,p,q,headfee,digits_,slots_⟩:=Fold.Pass.cut g (List.replicate a .digit) (List.replicate w .slot) heads_
  have d:=header_time g .digit .digit a a rfl digits_
  have wtd:=header_time g .slot .slot a w rfl slots_
  obtain ⟨u,hu,main⟩:=sequence_time g seq body_
  exact ⟨p+q+u,by omega,(d.join wtd).join main⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.file_time
