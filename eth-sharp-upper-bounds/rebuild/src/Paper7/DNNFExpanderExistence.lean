import Paper7.DNNFDisperser
import Paper7.DNNFCentral

/-! Turn the finite permutation disperser into an ordinary loopless,
degree-64 graph with balanced edge-expansion at least 1/12. -/

namespace Paper7.DNNF.Permutations

open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

def neighbors (f : Fin 32 → Equiv.Perm V) (v : V) : Finset V :=
  (Finset.univ.image (fun j : Fin 32 × Bool => if j.2 then f j.1 v else (f j.1).symm v)).erase v

omit [Fintype V] in
theorem mem_neighbors {f : Fin 32 → Equiv.Perm V} {a b : V} :
    b ∈ neighbors f a ↔ b≠a ∧ ∃ i, b=f i a ∨ b=(f i).symm a := by
  constructor
  · intro h
    obtain ⟨ne,h'⟩ := Finset.mem_erase.mp h
    obtain ⟨⟨i,s⟩,_,hi⟩ := Finset.mem_image.mp h'
    refine ⟨ne,i,?_⟩
    cases s
    · exact .inr hi.symm
    · exact .inl hi.symm
  · rintro ⟨ne,i,h | h⟩
    · exact Finset.mem_erase.mpr ⟨ne,Finset.mem_image.mpr ⟨(i,true),Finset.mem_univ _,h.symm⟩⟩
    · exact Finset.mem_erase.mpr ⟨ne,Finset.mem_image.mpr ⟨(i,false),Finset.mem_univ _,h.symm⟩⟩

def graph (f : Fin 32 → Equiv.Perm V) : Graph V where
  adj := neighbors f
  loopless := fun _ => Finset.notMem_erase _ _
  symm := by
    intro a b h
    obtain ⟨ne,i,hi | hi⟩ := mem_neighbors.mp h
    · exact mem_neighbors.mpr ⟨ne.symm,i,.inr (by simp [hi])⟩
    · exact mem_neighbors.mpr ⟨ne.symm,i,.inl (by simp [hi])⟩

omit [Fintype V] in
theorem graph_degree (f : Fin 32 → Equiv.Perm V) (v : V) : ((graph f).adj v).card ≤ 64 := by
  calc
    _ ≤ _ := Finset.card_le_card (Finset.erase_subset _ _)
    _ ≤ (Finset.univ : Finset (Fin 32 × Bool)).card := Finset.card_image_le
    _ = _ := by simp

theorem graph_expands {f : Fin 32 → Equiv.Perm V} {m : ℕ} (hf : Hits m f)
    (hn : Fintype.card V=4*m) (S : Finset V) (hS : Balanced (Fintype.card V) S) :
    Fintype.card V ≤ 12*((graph f).cross S).card := by
  classical
  by_contra! h
  let ends := ((graph f).cross S).image Prod.fst
  have hends : ends.card ≤ ((graph f).cross S).card := Finset.card_image_le
  obtain ⟨left,right⟩ := hS
  have hl : m ≤ (S \ ends).card := by
    have hle : S.card ≤ (S \ ends).card+ends.card := Finset.card_le_card_sdiff_add_card
    omega
  have hr : m ≤ Sᶜ.card := by
    have := Finset.card_add_card_compl S
    omega
  obtain ⟨A,hA,cA⟩ := Finset.exists_subset_card_eq hl
  obtain ⟨B,hB,cB⟩ := Finset.exists_subset_card_eq hr
  obtain ⟨i,v,hv,hw⟩ := hf A B cA cB
  obtain ⟨hvS,hve⟩ := Finset.mem_sdiff.mp (hA hv)
  have hwS : f i v ∉ S := Finset.mem_compl.mp (hB hw)
  have ne : f i v≠v := fun eq => hwS (eq.symm ▸ hvS)
  have adj : f i v ∈ (graph f).adj v := mem_neighbors.mpr ⟨ne,i,.inl rfl⟩
  have edge : (v,f i v)∈(graph f).cross S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvS,hwS,adj⟩
  exact hve (Finset.mem_image.mpr ⟨_,edge,rfl⟩)

theorem expander_exists (m : ℕ) (hm : 0<m) :
    ∃ G : Graph (Fin (4*m)), (∀ v, (G.adj v).card≤64) ∧
      ∀ S, Balanced (4*m) S → 4*m ≤ 12*(G.cross S).card := by
  obtain ⟨f,hf⟩ := exists_hits (V := Fin (4*m)) hm (Fintype.card_fin _)
  exact ⟨graph f,graph_degree f,fun S hS => by
    simpa only [Fintype.card_fin] using graph_expands hf (Fintype.card_fin _) S (by simpa only [Fintype.card_fin] using hS)⟩

end Paper7.DNNF.Permutations

#print axioms Paper7.DNNF.Permutations.graph_expands
#print axioms Paper7.DNNF.Permutations.expander_exists
