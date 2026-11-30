import Paper7.DNNFOriginalPublicModelDAG

/-! Changing the type of a gate variable along a bijection preserves
every gate index, child, sign, bit pattern and model. This turns the
single original name interval back into its visible and hidden parts. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitRows BitStream DefinitionalCNF OrdinaryFile.Writer

def renameGate (f : V→U):Gate V J→Gate U J
  | .const b=>.const b | .lit x b=>.lit (f x) b | .branch b t=>.branch b t
def renameDAG (f : V→U) (D : DAG V g):DAG U g:=⟨fun i=>renameGate f (D.node i),D.root⟩

theorem variable_sem (f : V→U) (D : DAG V g) (z : U→Bool) (i : Fin g):
    (renameDAG f D).sem z i↔D.sem (z ∘ f) i:=by
  rw [DAG.sem.eq_1 (renameDAG f D),DAG.sem.eq_1 D]
  change (renameGate f (D.node i)).sem _ _ ↔ _
  cases node:D.node i with
  | const=>rfl
  | lit=>rfl
  | branch b kids=>
    have ih (s : Bool):=(variable_sem f D z (down i (kids s)))
    cases b with | false=>exact exists_congr ih | true=>exact forall_congr' ih
termination_by i.val
decreasing_by exact (kids s).isLt

theorem variable_scope [DecidableEq V] [DecidableEq U] (f : V→U) (D : DAG V g) (i : Fin g):
    (renameDAG f D).scope i=(D.scope i).image f:=by
  rw [DAG.scope.eq_1 (renameDAG f D),DAG.scope.eq_1 D]
  change (renameGate f (D.node i)).scope _=_
  cases node:D.node i with
  | const=>simp [renameGate,Gate.scope]
  | lit=>simp [renameGate,Gate.scope]
  | branch b kids=>
    simp only [renameGate,Gate.scope,Finset.image_union]
    exact congrArg₂ (·∪·) (variable_scope f D (down i (kids false))) (variable_scope f D (down i (kids true)))
termination_by i.val
decreasing_by
  · exact (kids false).isLt
  · exact (kids true).isLt

theorem preserves_branch (e : V→U) (D : DAG V g) (i : Fin g) (b : Bool) (f : Bool→Fin i.val)
    (hit:(renameDAG e D).node i=.branch b f):D.node i=.branch b f:=by
  change renameGate e (D.node i)=_ at hit
  cases h:D.node i <;> simp_all [renameGate]

theorem variable_decomp [DecidableEq U] [DecidableEq V] (e : V≃U) (D : DAG V g) (dec:D.Decomp):(renameDAG e D).Decomp:=by
  intro i f hit
  have old:=dec i f (preserves_branch _ _ _ _ _ hit)
  rw [variable_scope,variable_scope]
  apply Finset.disjoint_left.mpr
  intro x a b
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp a
  obtain ⟨u,hu,eq⟩:=Finset.mem_image.mp b
  exact Finset.disjoint_left.mp old hv (e.injective eq ▸ hu)

theorem variable_det (e : V→U) (D : DAG V g) (det:D.Deterministic):(renameDAG e D).Deterministic:=by
  intro i f hit z sat
  exact det i f (preserves_branch _ _ _ _ _ hit) (z ∘ e)
    ⟨(variable_sem e D z _).mp sat.1,(variable_sem e D z _).mp sat.2⟩

theorem variable_pins (e : V≃Fin m) (D : DAG (Fin m) g):
    dagPins e (renameDAG e.symm D)=dagPins (Equiv.refl _) D:=by
  funext p
  cases p with
  | inr=>rfl
  | inl v=>
    obtain ⟨i,q⟩:=v
    change gatePins e (renameGate e.symm (D.node i)) q=gatePins (Equiv.refl _) (D.node i) q
    cases h:D.node i <;> cases q <;> simp [renameGate,gatePins]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.variable_decomp
