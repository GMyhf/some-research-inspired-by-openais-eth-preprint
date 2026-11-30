import Paper7.DegreeThreeSplitPaths

/-! Exact adjacency after splitting the designated vertex. There are
no outgoing arcs from the new finish and no incoming arcs to the start. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Split
open scoped Classical
variable {V E:Type}

theorem adjacent_old (G:Graph V E) (s x y:V):
    (graph G s).adjacent (.inl x) (.inl y) ↔ G.adjacent x y ∧ y≠s:=by
  constructor
  · rintro ⟨e,hs,hd⟩
    change (if G.dst e=s then Sum.inr (0:Fin 1) else Sum.inl (G.dst e))=Sum.inl y at hd
    by_cases same:G.dst e=s
    · rw [if_pos same] at hd
      cases hd
    · rw [if_neg same] at hd
      have hy:=Sum.inl.inj hd
      exact ⟨⟨e,Sum.inl.inj hs,hy⟩,fun h=>same (hy.trans h)⟩
  · rintro ⟨⟨e,hs,hd⟩,ne⟩
    refine ⟨e,congrArg Sum.inl hs,?_⟩
    change (if G.dst e=s then Sum.inr (0:Fin 1) else Sum.inl (G.dst e))=Sum.inl y
    rw [hd,if_neg ne]

theorem adjacent_finish (G:Graph V E) (s x:V):
    (graph G s).adjacent (.inl x) (.inr 0) ↔ G.adjacent x s:=by
  constructor
  · rintro ⟨e,hs,hd⟩
    refine ⟨e,Sum.inl.inj hs,?_⟩
    change (if G.dst e=s then Sum.inr (0:Fin 1) else Sum.inl (G.dst e))=Sum.inr 0 at hd
    by_cases same:G.dst e=s
    · exact same
    · rw [if_neg same] at hd
      cases hd
  · rintro ⟨e,hs,hd⟩
    refine ⟨e,congrArg Sum.inl hs,?_⟩
    change (if G.dst e=s then Sum.inr (0:Fin 1) else Sum.inl (G.dst e))=Sum.inr 0
    rw [if_pos hd]

theorem no_finish (G:Graph V E) (s:V) (y:V⊕Fin 1):
    ¬(graph G s).adjacent (.inr 0) y:=by
  rintro ⟨e,hs,_⟩
  cases hs

end Paper7.DegreeThreeHamiltonian.Split
#print axioms Paper7.DegreeThreeHamiltonian.Split.adjacent_old
