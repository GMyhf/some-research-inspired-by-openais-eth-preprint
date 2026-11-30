import Paper7.DNNFCover
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Crossing edges, forced bits and packing disjoint closed neighborhoods.
The expansion assumption is measured on the actual finite simple graph. -/

namespace Paper7.DNNF

open scoped BigOperators

variable {V : Type} [DecidableEq V] [Fintype V]

structure Graph (V : Type) where
  adj : V → Finset V
  symm : ∀ {a b}, b ∈ adj a → a ∈ adj b
  loopless : ∀ a, a ∉ adj a

def Graph.pos (G : Graph V) (x : V → Bool) := ∀ a b, b∈G.adj a → x a=true ∨ x b=true

def Graph.closed (G : Graph V) (a : V) := insert a (G.adj a)

def Graph.two (G : Graph V) (a : V) := (G.closed a).biUnion G.closed

def Graph.cross (G : Graph V) (S : Finset V) : Finset (V × V) :=
  Finset.univ.filter fun e => e.1∈S ∧ e.2∉S ∧ e.2∈G.adj e.1

noncomputable def forced (R : (V → Bool) → Prop) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∀ x, R x → x v=true

omit [DecidableEq V] in
theorem mem_forced {R : (V → Bool) → Prop} {v : V} :
    v∈forced R ↔ ∀ x, R x → x v=true := by classical simp [forced]

omit [Fintype V] in
theorem Graph.closed_symm (G : Graph V) {a b : V} (h : a∈G.closed b) : b∈G.closed a := by
  rcases Finset.mem_insert.mp h with e | h'
  · subst b; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (G.symm h')

theorem Graph.cross_forces (G : Graph V) {S : Finset V} {R : (V → Bool) → Prop}
    (hr : Rectangle S R) (hs : ∀ x, R x → G.pos x) {a b : V} (e : (a,b)∈G.cross S) :
    a∈forced R ∨ b∈forced R := by
  classical
  obtain ⟨ha,hb,he⟩ := (Finset.mem_filter.mp e).2
  by_contra! h
  simp only [mem_forced,not_forall] at h
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  obtain ⟨hx',vx⟩ := hx
  obtain ⟨hy',vy⟩ := hy
  have := hs _ (hr x y hx' hy') a b he
  simp [mix,ha,hb,vx,vy] at this

theorem Graph.cross_le_forced (G : Graph V) {S : Finset V} {R : (V → Bool) → Prop}
    (hr : Rectangle S R) (hs : ∀ x, R x → G.pos x) (Δ : ℕ) (hd : ∀ a, (G.adj a).card ≤ Δ) :
    (G.cross S).card ≤ (forced R).card*Δ := by
  classical
  let incidence (v : V) := (G.adj v).image (fun u => if v∈S then (v,u) else (u,v))
  have hsub : G.cross S ⊆ (forced R).biUnion incidence := by
    rintro ⟨a,b⟩ he
    obtain ⟨ha,hb,hab⟩ := (Finset.mem_filter.mp he).2
    rcases G.cross_forces hr hs he with hf | hf
    · exact Finset.mem_biUnion.mpr ⟨a,hf,Finset.mem_image.mpr ⟨b,hab,by simp [ha]⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨b,hf,Finset.mem_image.mpr ⟨a,G.symm hab,by simp [hb]⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ forced R, (incidence v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ forced R, Δ := Finset.sum_le_sum (fun v _ => Finset.card_image_le.trans (hd v))
    _ = _ := by simp

omit [Fintype V] in
theorem Graph.closed_card (G : Graph V) (Δ : ℕ) (hd : ∀ a, (G.adj a).card ≤ Δ) (v) :
    (G.closed v).card ≤ Δ+1 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hd v) 1)

omit [Fintype V] in
theorem Graph.two_card (G : Graph V) (Δ : ℕ) (hd : ∀ a, (G.adj a).card ≤ Δ) (v) :
    (G.two v).card ≤ 1+Δ^2 := by
  classical
  let newAt (u : V) := insert u ((G.adj u).erase v)
  have hsub : G.two v ⊆ insert v ((G.adj v).biUnion newAt) := by
    intro x hx
    obtain ⟨u,hu,hx⟩ := Finset.mem_biUnion.mp hx
    by_cases e : x=v
    · exact Finset.mem_insert.mpr (.inl e)
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp hu with h | huv
    · subst u
      have hxv := (Finset.mem_insert.mp hx).resolve_left e
      exact Finset.mem_biUnion.mpr ⟨x,hxv,Finset.mem_insert_self _ _⟩
    · refine Finset.mem_biUnion.mpr ⟨u,huv,?_⟩
      rcases Finset.mem_insert.mp hx with h | hx'
      · exact Finset.mem_insert.mpr (.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,hx'⟩)
  have hnew (u) (hu : u∈G.adj v) : (newAt u).card ≤ Δ := by
    have h := Finset.card_insert_le u ((G.adj u).erase v)
    rw [Finset.card_erase_of_mem (G.symm hu)] at h
    have hp := Finset.card_pos.mpr ⟨v,G.symm hu⟩
    have := hd u
    dsimp [newAt]
    omega
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ((G.adj v).biUnion newAt).card+1 := Finset.card_insert_le _ _
    _ ≤ (∑ u∈G.adj v, (newAt u).card)+1 := Nat.add_le_add_right Finset.card_biUnion_le 1
    _ ≤ (∑ _u∈G.adj v, Δ)+1 := Nat.add_le_add_right (Finset.sum_le_sum hnew) 1
    _ ≤ Δ*Δ+1 := by simpa using Nat.add_le_add_right (Nat.mul_le_mul_right Δ (hd v)) 1
    _ = _ := by simp [pow_two,Nat.add_comm]

omit [Fintype V] in
theorem Graph.packing (G : Graph V) (Δ : ℕ) (hd : ∀ a, (G.adj a).card ≤ Δ) (S : Finset V) :
    ∃ B ⊆ S, B.toSet.PairwiseDisjoint G.closed ∧ S.card ≤ B.card*(1+Δ^2) := by
  classical
  let candidates := S.powerset.filter (fun B => B.toSet.PairwiseDisjoint G.closed)
  have hempty : ∅∈candidates := by simp [candidates,Set.PairwiseDisjoint]
  obtain ⟨B,hB,hm⟩ := candidates.exists_max_image Finset.card ⟨_,hempty⟩
  obtain ⟨hb,disj⟩ := Finset.mem_filter.mp hB
  have hsub : S ⊆ B.biUnion G.two := by
    intro a ha
    by_contra h
    have free (b) (hb' : b∈B) : Disjoint (G.closed a) (G.closed b) := by
      apply Finset.disjoint_left.mpr
      intro u hu huv
      exact h (Finset.mem_biUnion.mpr ⟨b,hb',Finset.mem_biUnion.mpr ⟨u,huv,G.closed_symm hu⟩⟩)
    have fresh : a∉B := by
      intro ha'
      exact Finset.disjoint_left.mp (free a ha') (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    have enlarged : insert a B∈candidates := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha (Finset.mem_powerset.mp hb)),?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.mp (show u∈insert a B from hu) with eau | hBu
      · subst u
        rcases Finset.mem_insert.mp (show v∈insert a B from hv) with eav | hBv
        · exact (huv eav.symm).elim
        · exact free v hBv
      · rcases Finset.mem_insert.mp (show v∈insert a B from hv) with eav | hBv
        · subst v; exact (free u hBu).symm
        · exact disj hBu hBv huv
    have := hm _ enlarged
    rw [Finset.card_insert_of_notMem fresh] at this
    omega
  refine ⟨B,Finset.mem_powerset.mp hb,disj,?_⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ b∈B, (G.two b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b∈B, (1+Δ^2) := Finset.sum_le_sum (fun b _ => G.two_card Δ hd b)
    _ = _ := by simp

end Paper7.DNNF

#print axioms Paper7.DNNF.Graph.cross_forces
#print axioms Paper7.DNNF.Graph.cross_le_forced
#print axioms Paper7.DNNF.Graph.two_card
#print axioms Paper7.DNNF.Graph.packing
