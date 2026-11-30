import Paper7.TruthPins

namespace Paper7.SparseHamiltonian

open MvPolynomial
open scoped BigOperators Classical

variable {E R : Type} [Fintype E] [CommRing R]

noncomputable def support (w : E → R) : Finset E := Finset.univ.filter (fun e => w e≠0)

theorem support_from_indices (w : E → R) (idx : E → ℕ) (hzero : ∀ e,idx e=0 → w e=0) :
    (support w).card≤∑ e,idx e := by
  calc
    _=∑ e∈support w,1 := by simp
    _≤∑ e∈support w,idx e := Finset.sum_le_sum (fun e he => by
      have hn := (Finset.mem_filter.mp he).2
      have hi : idx e≠0 := fun h => hn (hzero e h)
      omega)
    _≤∑ e,idx e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem family_value (C : Finset (Finset E)) (N : ℕ) (hc : ∀ c∈C,c.card=N)
    (w : E → R) (hs : (support w).card≤N) :
    (∑ c∈C,∏ e∈c,w e)=if support w∈C then ∏ e∈support w,w e else 0 := by
  have term (c : Finset E) (hC : c∈C) (hne : c≠support w) : (∏ e∈c,w e)=0 := by
    have hn : ¬c⊆support w := by
      intro hh
      apply hne
      exact Finset.eq_of_subset_of_card_le hh (by rw [hc c hC]; exact hs)
    obtain ⟨e,he,hnot⟩ := Finset.not_subset.mp hn
    have hz : w e=0 := by simpa [support] using hnot
    exact Finset.prod_eq_zero he hz
  by_cases hm : support w∈C
  · rw [if_pos hm]
    exact Finset.sum_eq_single (support w) (fun c hc hn => term c hc hn)
      (fun h => False.elim (h hm))
  · rw [if_neg hm]
    exact Finset.sum_eq_zero (fun c hc => term c hc (fun h => hm (h ▸ hc)))

variable [DecidableEq E] {N : ℕ}

noncomputable def selected (w : E → R) : E → Bool := fun e => decide (w e≠0)

omit [DecidableEq E] in
theorem selected_support (w : E → R) : HamiltonianFamily.selected (selected w)=support w := by
  ext e
  simp [HamiltonianFamily.selected,selected,support]

noncomputable def evaluate (src : E → Fin N) (out incoming : Fin N → List E) (root : Fin N)
    (w : E → R) : R :=
  if (MatchingCircuit.hamiltonian src out incoming root).eval (selected w) then
    ∏ e,if w e=0 then 1 else w e else 0

theorem correct (src dst : E → Fin N) (out incoming : Fin N → List E)
    (hout : ∀ v e,e∈out v ↔ src e=v) (hin : ∀ v e,e∈incoming v ↔ dst e=v)
    (root : Fin N) (w : E → R) (hs : (support w).card≤N) :
    evaluate src out incoming root w=
      ∑ c∈HamiltonianFamily.family src dst,∏ e∈c,w e := by
  rw [family_value _ N (HamiltonianFamily.family_card src dst) w hs,evaluate]
  have hp : (∏ e,if w e=0 then 1 else w e)=∏ e∈support w,w e := by
    rw [support,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro e _
    by_cases h : w e=0 <;> simp [h]
  rw [hp]
  simp only [TruthPins.hamiltonian_accepts src dst out incoming hout hin root,selected_support]
  split_ifs <;> rfl

theorem graph_value (G : Fin N → Fin N → Bool) (root : Fin N) (w : Fin N×Fin N → R)
    (hs : (support (fun e : PermanentEncoding.Edge G => w e.val)).card≤N) :
    evaluate (PermanentEncoding.src G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
      root (fun e => w e.val)=HamiltonianPolynomial.polynomial G w := by
  rw [correct _ (PermanentEncoding.dst G) _ _ (GraphEdgeLists.mem_out G) (GraphEdgeLists.mem_incoming G)
    root _ hs,HamiltonianFamily.actual_graph]

theorem indexed_grid (G : Fin N → Fin N → Bool) (root : Fin N) (w : Fin N×Fin N → R)
    (idx : PermanentEncoding.Edge G → ℕ) (hi : (∑ e,idx e)≤N)
    (hz : ∀ e,idx e=0 → w e.val=0) :
    evaluate (PermanentEncoding.src G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
      root (fun e => w e.val)=HamiltonianPolynomial.polynomial G w :=
  graph_value G root w ((support_from_indices _ idx hz).trans hi)

#print axioms support_from_indices
#print axioms family_value
#print axioms graph_value
#print axioms indexed_grid

end Paper7.SparseHamiltonian
