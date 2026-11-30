import Paper7.DegreeThreeSplitPermutation
import Paper7.DegreeThreeArcDegree

/-! Splitting one vertex converts all spanning successor permutations
bijectively into the original designated-endpoint Hamiltonian paths. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Split
open Equiv PermissionPathRelabel
open scoped Classical
variable {V E:Type} [Fintype V]

def graph (G:Graph V E) (s:V):Graph (V⊕Fin 1) E where
  src e:=.inl (G.src e)
  dst e:=if G.dst e=s then .inr 0 else .inl (G.dst e)

omit [Fintype V] in
theorem collapse_target (G:Graph V E) (s:V) (e:E):
    collapse s ((graph G s).dst e)=G.dst e:=by
  change collapse s (if G.dst e=s then .inr 0 else .inl (G.dst e))=G.dst e
  split_ifs with h
  · exact h.symm
  · rfl

def path (G:Graph V E) (s:V) (p:G.Supported):
    Endpoints (graph G s).adjacent (.inl s) (.inr 0):=
  ⟨⟨next p.val s,spans p.val s p.property.1⟩,finish p.val s,by
    intro z nz
    rcases z with x|i
    · obtain ⟨e,hs,hd⟩:=p.property.2 x
      refine ⟨e,congrArg Sum.inl hs,?_⟩
      change (if G.dst e=s then .inr 0 else .inl (G.dst e))=next p.val s (.inl x)
      rw [old,hd]
    · have eq:i=0:=Subsingleton.elim _ _
      exact False.elim (nz (congrArg Sum.inr eq))⟩

theorem path_injective (G:Graph V E) (s:V):Function.Injective (path G s):=by
  intro p q eq
  apply Subtype.ext
  exact injective s (congrArg (fun z:Endpoints (graph G s).adjacent (.inl s) (.inr 0)=>z.val.val) eq)

theorem path_surjective (G:Graph V E) (s:V):Function.Surjective (path G s):=by
  intro p
  obtain ⟨f,eq⟩:=recover s p.val.val p.property.1
  have span:f.IsCycleOn Set.univ:=spans_back f s (eq.symm ▸ p.val.property)
  have allowed:MatchingPermutation.Allowed G.src G.dst f:=by
    intro x
    obtain ⟨e,hs,hd⟩:=p.property.2 (.inl x) (by simp)
    refine ⟨e,Sum.inl.inj hs,?_⟩
    calc
      G.dst e=collapse s ((graph G s).dst e):=(collapse_target G s e).symm
      _=collapse s (p.val.val (.inl x)):=congrArg (collapse s) hd
      _=collapse s (next f s (.inl x)):=congrArg (fun q:Perm (V⊕Fin 1)=>collapse s (q (.inl x))) eq.symm
      _=f x:=collapse_next f s x
  refine ⟨⟨f,span,allowed⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact eq

def cyclePathEquiv (G:Graph V E) (s:V):
    G.Supported≃Endpoints (graph G s).adjacent (.inl s) (.inr 0):=
  Equiv.ofBijective (path G s) ⟨path_injective G s,path_surjective G s⟩

end Paper7.DegreeThreeHamiltonian.Split
#print axioms Paper7.DegreeThreeHamiltonian.Split.cyclePathEquiv
