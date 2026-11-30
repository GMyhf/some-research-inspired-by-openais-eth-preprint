import Paper7.DNNFExplicitActions
import Paper7.DNNFExpansion

/-! An executable loopless simple graph given by ten modular permutation
labels and their inverses. There is no choice of a graph or adjacency table. -/
namespace Paper7.DNNF.Explicit
variable {V J : Type} [DecidableEq V] [Fintype J]

def permutationNeighbors (e : J→Equiv.Perm V) (v : V) : Finset V :=
  (Finset.univ.image (fun p : J×Bool=>if p.2 then e p.1 v else (e p.1).symm v)).erase v

theorem permutation_mem (e : J→Equiv.Perm V) (a b : V) :
    b∈permutationNeighbors e a↔b≠a ∧ ∃j,b=e j a ∨ b=(e j).symm a := by
  constructor
  · intro h
    obtain ⟨ne,mem⟩:=Finset.mem_erase.mp h
    obtain ⟨⟨j,s⟩,_,eq⟩:=Finset.mem_image.mp mem
    refine ⟨ne,j,?_⟩
    cases s
    · exact Or.inr eq.symm
    · exact Or.inl eq.symm
  · rintro ⟨ne,j,eq|eq⟩
    · exact Finset.mem_erase.mpr ⟨ne,Finset.mem_image.mpr ⟨(j,true),Finset.mem_univ _,eq.symm⟩⟩
    · exact Finset.mem_erase.mpr ⟨ne,Finset.mem_image.mpr ⟨(j,false),Finset.mem_univ _,eq.symm⟩⟩

def permutationGraph (e : J→Equiv.Perm V) : Graph V where
  adj:=permutationNeighbors e
  loopless:=fun _=>Finset.notMem_erase _ _
  symm:=by
    intro a b h
    obtain ⟨ne,j,eq|eq⟩:=(permutation_mem e a b).mp h
    · exact (permutation_mem e b a).mpr ⟨ne.symm,j,Or.inr (by simp [eq])⟩
    · exact (permutation_mem e b a).mpr ⟨ne.symm,j,Or.inl (by simp [eq])⟩

theorem permutation_degree (e : J→Equiv.Perm V) (v : V) :
    ((permutationGraph e).adj v).card≤2*Fintype.card J := by
  calc
    _≤_:=Finset.card_le_card (Finset.erase_subset _ _)
    _≤(Finset.univ : Finset (J×Bool)).card:=Finset.card_image_le
    _=2*Fintype.card J:=by simp [Nat.mul_comm]

abbrev Generator := (Fin 4×Bool)⊕Bool

def generator (N : ℕ) : Generator→Equiv.Perm (Square N)
  | .inl (j,b)=>outwardEquiv j b
  | .inr b=>shiftEquiv b

def graph (N : ℕ) : Graph (Square N) := permutationGraph (generator N)

theorem graph_degree (N : ℕ) (v : Square N) : ((graph N).adj v).card≤20 := by
  simpa [graph,Generator] using permutation_degree (generator N) v

theorem generator_edge (N : ℕ) (j : Generator) (v : Square N) (ne : generator N j v≠v) :
    generator N j v∈(graph N).adj v :=
  (permutation_mem _ _ _).mpr ⟨ne,j,Or.inl rfl⟩

theorem graph_index (N : ℕ) (v u : Square N) :
    u∈(graph N).adj v↔u≠v ∧ ∃j : Generator,u=generator N j v ∨ u=(generator N j).symm v :=
  permutation_mem _ _ _

#print axioms graph_degree
#print axioms graph_index
end Paper7.DNNF.Explicit
