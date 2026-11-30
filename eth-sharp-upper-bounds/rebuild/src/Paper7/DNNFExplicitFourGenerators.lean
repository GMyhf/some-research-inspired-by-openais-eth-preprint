import Paper7.DNNFExplicitCuts

namespace Paper7.DNNF.Explicit

def fourGenerator (N : ℕ) : Bool⊕Bool→Equiv.Perm (Square N)
  | .inl b=>outwardEquiv 0 b
  | .inr b=>shiftEquiv b

def fourGraph (N : ℕ) : Graph (Square N) := permutationGraph (fourGenerator N)

theorem outward_four (N : ℕ) (j : Fin 4) (b : Bool) :
    ∃c,outwardEquiv (N:=N) j b=outwardEquiv 0 c ∨
      outwardEquiv (N:=N) j b=(outwardEquiv 0 c).symm := by
  fin_cases j
  · exact ⟨b,Or.inl rfl⟩
  · refine ⟨!b,Or.inr ?_⟩
    apply Equiv.ext
    intro z
    cases b <;> apply Prod.ext <;> simp [outwardEquiv,outwardM,undoM,rotateM,unrotateM,shearM,unshearM] <;> ring
  · refine ⟨b,Or.inl ?_⟩
    apply Equiv.ext
    intro z
    cases b <;> apply Prod.ext <;> simp [outwardEquiv,outwardM,rotateM,unrotateM,shearM] <;> ring
  · refine ⟨!b,Or.inr ?_⟩
    apply Equiv.ext
    intro z
    cases b <;> apply Prod.ext <;> simp [outwardEquiv,outwardM,undoM,rotateM,unrotateM,shearM,unshearM] <;> ring

theorem permutation_inclusion {V J K : Type} [DecidableEq V] [Fintype J] [Fintype K]
    (e : J→Equiv.Perm V) (f : K→Equiv.Perm V)
    (labels : ∀j,∃k,e j=f k ∨ e j=(f k).symm) (v : V) :
    permutationNeighbors e v⊆permutationNeighbors f v := by
  intro u h
  obtain ⟨ne,j,dir⟩:=(permutation_mem e v u).mp h
  obtain ⟨k,eq|eq⟩:=labels j
  · exact (permutation_mem f v u).mpr ⟨ne,k,by simpa only [eq] using dir⟩
  · apply (permutation_mem f v u).mpr
    refine ⟨ne,k,?_⟩
    simpa only [eq,Equiv.symm_symm,or_comm] using dir

theorem four_adjacency (N : ℕ) (v : Square N) : (fourGraph N).adj v=(graph N).adj v := by
  apply Finset.Subset.antisymm
  · apply permutation_inclusion (fourGenerator N) (generator N)
    intro j
    cases j with
    | inl b=>exact ⟨.inl (0,b),Or.inl rfl⟩
    | inr b=>exact ⟨.inr b,Or.inl rfl⟩
  · apply permutation_inclusion (generator N) (fourGenerator N)
    intro j
    cases j with
    | inl jb=>
      obtain ⟨c,eq⟩:=outward_four N jb.1 jb.2
      exact ⟨.inl c,eq⟩
    | inr b=>exact ⟨.inr b,Or.inl rfl⟩

theorem degree_eight (N : ℕ) (v : Square N) : ((graph N).adj v).card≤8 := by
  rw [←four_adjacency]
  simpa only [Fintype.card_sum,Fintype.card_bool] using permutation_degree (fourGenerator N) v

theorem four_index (N : ℕ) (v u : Square N) :
    u∈(graph N).adj v↔u≠v ∧ ∃j : Bool⊕Bool,u=fourGenerator N j v ∨ u=(fourGenerator N j).symm v := by
  rw [←four_adjacency]
  exact permutation_mem _ _ _

#print axioms four_adjacency
#print axioms degree_eight
end Paper7.DNNF.Explicit
