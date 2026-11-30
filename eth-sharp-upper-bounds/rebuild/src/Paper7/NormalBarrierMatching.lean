import Paper7.DNNFExpanderExistence
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Extract an induced crossing matching from every balanced cut in the
actual bounded-degree graph. Each selected crossing edge destroys at
most 2(Δ+1)Δ candidates, counting conflicts in the entire graph. -/

namespace Paper7.NormalBarrier.Crossing
open DNNF
open scoped BigOperators
variable {V:Type} [Fintype V] [DecidableEq V]

def ends (p:V×V) : Finset V := {p.1,p.2}
def conflict (G:Graph V) (p q:V×V) := ∃a∈ends p,∃b∈ends q,b∈G.closed a

omit [Fintype V] in
theorem conflict_symm (G:Graph V) {p q:V×V} (h:conflict G p q) : conflict G q p := by
  obtain ⟨a,ha,b,hb,edge⟩ := h
  exact ⟨b,hb,a,ha,G.closed_symm edge⟩

omit [Fintype V] in
theorem conflicts_self (G:Graph V) (p:V×V) : conflict G p p :=
  ⟨p.1,by simp [ends],p.1,by simp [ends],Finset.mem_insert_self ..⟩

def oriented (G:Graph V) (S:Finset V) (v:V) :=
  (G.adj v).image (fun u => if v∈S then (v,u) else (u,v))

def removed (G:Graph V) (S:Finset V) (p:V×V) :=
  (G.closed p.1 ∪ G.closed p.2).biUnion (oriented G S)

theorem removed_of_conflict (G:Graph V) (S:Finset V) {p q:V×V} (hq:q∈G.cross S) (h:conflict G p q) : q∈removed G S p := by
  obtain ⟨a,ha,b,hb,join⟩ := h
  obtain ⟨left,right,edge⟩ := (Finset.mem_filter.mp hq).2
  have near : b∈G.closed p.1 ∪ G.closed p.2 := by
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact Finset.mem_union_left _ join
    · obtain rfl := Finset.mem_singleton.mp ha
      exact Finset.mem_union_right _ join
  apply Finset.mem_biUnion.mpr; refine ⟨b,near,?_⟩
  rcases Finset.mem_insert.mp hb with h|h
  · subst b; exact Finset.mem_image.mpr ⟨q.2,edge,by simp [left]⟩
  · obtain rfl := Finset.mem_singleton.mp h
    exact Finset.mem_image.mpr ⟨q.1,G.symm edge,by simp [right]⟩

omit [Fintype V] in
theorem removed_size (G:Graph V) (Δ:ℕ) (deg:∀v,(G.adj v).card≤Δ) (S:Finset V) (p:V×V) :
    (removed G S p).card≤2*(Δ+1)*Δ := by
  let T := G.closed p.1 ∪ G.closed p.2
  have size : T.card≤2*(Δ+1) :=
    (Finset.card_union_le ..).trans (by have a := G.closed_card Δ deg p.1; have b := G.closed_card Δ deg p.2; omega)
  calc
    _ ≤ ∑v∈T,(oriented G S v).card := Finset.card_biUnion_le
    _ ≤ ∑_v∈T,Δ := Finset.sum_le_sum fun v _ => Finset.card_image_le.trans (deg v)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right Δ size

structure Matching (G:Graph V) (S:Finset V) where
  edges : Finset (V×V)
  crosses : edges⊆G.cross S
  induced : edges.toSet.Pairwise (fun p q => ¬conflict G p q)

theorem induced_matching (G:Graph V) (Δ:ℕ) (deg:∀v,(G.adj v).card≤Δ) (S:Finset V) :
    ∃M:Matching G S,(G.cross S).card≤M.edges.card*(2*(Δ+1)*Δ) := by
  classical
  let legal := (G.cross S).powerset.filter (fun B => B.toSet.Pairwise (fun p q => ¬conflict G p q))
  obtain ⟨B,hB,maximal⟩ := legal.exists_max_image Finset.card ⟨∅,by simp [legal]⟩
  obtain ⟨subset,sep⟩ := Finset.mem_filter.mp hB
  have inc := Finset.mem_powerset.mp subset
  have covers : G.cross S⊆B.biUnion (removed G S) := by
    intro p hp
    by_contra miss
    have free (q) (hq:q∈B) : ¬conflict G q p := fun h => miss (Finset.mem_biUnion.mpr ⟨q,hq,removed_of_conflict G S hp h⟩)
    have fresh : p∉B := fun h => free p h (conflicts_self G p)
    have enlarged : insert p B∈legal := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp inc),?_⟩
      intro a ha c hc ne
      rcases Finset.mem_insert.mp ha with hap|ha'
      · rcases Finset.mem_insert.mp hc with hcp|hc'
        · exact (ne (hap.trans hcp.symm)).elim
        · exact fun h => free c hc' (hap ▸ conflict_symm G h)
      · rcases Finset.mem_insert.mp hc with hcp|hc'
        · exact fun h => free a ha' (hcp ▸ h)
        · exact sep ha' hc' ne
    have bigger := maximal _ enlarged
    rw [Finset.card_insert_of_notMem fresh] at bigger
    omega
  refine ⟨⟨B,inc,sep⟩,?_⟩
  calc
    _ ≤ _ := Finset.card_le_card covers
    _ ≤ ∑p∈B,(removed G S p).card := Finset.card_biUnion_le
    _ ≤ ∑_p∈B,2*(Δ+1)*Δ := Finset.sum_le_sum fun p _ => removed_size G Δ deg S p
    _ = _ := by simp

theorem family (m:ℕ) (hm:0<m) :
    ∃G:Graph (Fin (4*m)),(∀v,(G.adj v).card≤64) ∧
      ∀S,Balanced (4*m) S→∃M:Matching G S,4*m≤99840*M.edges.card := by
  obtain ⟨G,deg,exp⟩ := Permutations.expander_exists m hm
  refine ⟨G,deg,?_⟩
  intro S bal
  obtain ⟨M,c⟩ := induced_matching G 64 deg S
  exact ⟨M,(exp S bal).trans (by linarith only [c])⟩

end Paper7.NormalBarrier.Crossing

#print axioms Paper7.NormalBarrier.Crossing.induced_matching
#print axioms Paper7.NormalBarrier.Crossing.family
