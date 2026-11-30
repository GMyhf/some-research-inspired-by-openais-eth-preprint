import Paper7.DegreeThreeBaseRecoverNext

/-! Recover the initial parallel variable-edge choices. Together with
the recovered clause orders this reconstructs the entire named tour. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Base
open Equiv
open scoped Classical
variable {n m:ℕ}

def recoveredAssignment (t:(graph n m).Tour) (v:Fin n):Bool:=
  decide (t.edge (variable_ v 0)=.inr (.inl v))

theorem first_edge (t:(graph n m).Tour) (v:Fin n):
    t.edge (variable_ v 0)=.inl (variable_ v 0) ∨
      t.edge (variable_ v 0)=.inr (.inl v):=by
  have hs:=t.source (variable_ v 0)
  rcases eq:t.edge (variable_ v 0) with w|(u|⟨c,i⟩)
  · rw [eq] at hs
    exact .inl (congrArg Sum.inl hs)
  · rw [eq] at hs
    have same:u=v:=(Prod.mk.inj (Sum.inl.inj hs)).1
    subst u
    exact .inr rfl
  · rw [eq] at hs
    cases hs

theorem recovered_first (t:(graph n m).Tour) (v:Fin n):
    chosenEdge (recoveredAssignment t) (recoveredChoice t) (variable_ v 0)=
      t.edge (variable_ v 0):=by
  rcases first_edge t v with h|h
  · simp only [variable_] at h
    simp [chosenEdge,recoveredAssignment,variable_,h]
  · simp only [variable_] at h
    simp [chosenEdge,recoveredAssignment,variable_,h]

theorem reconstructed (t:(graph n m).Tour):
    generate (recoveredAssignment t) (recoveredChoice t)=t:=by
  apply Graph.Tour.ext
  funext v
  let g:=generate (recoveredAssignment t) (recoveredChoice t)
  have hs:(graph n m).src (g.edge v)=(graph n m).src (t.edge v):=
    (g.source v).trans (t.source v).symm
  have hd:(graph n m).dst (g.edge v)=(graph n m).dst (t.edge v):=by
    rw [g.target,t.target]
    exact (congrArg (fun f:Perm (Vertex n m)=>f v) (recovered_next t)).symm
  rcases parallel_cases (g.edge v) (t.edge v) hs hd with same|⟨u,side⟩
  · exact same
  · have at_:v=variable_ u 0:=by
      rcases side with ⟨h,_⟩|⟨h,_⟩
      · have source:=g.source v
        rw [h] at source
        exact source.symm
      · have source:=t.source v
        rw [h] at source
        exact source.symm
    subst v
    exact recovered_first t u

end Paper7.DegreeThreeHamiltonian.Base
#print axioms Paper7.DegreeThreeHamiltonian.Base.reconstructed
