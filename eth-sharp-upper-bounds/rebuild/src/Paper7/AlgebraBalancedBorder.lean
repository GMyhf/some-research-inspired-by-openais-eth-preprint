import Paper7.AlgebraBalancedGraph

/-! The advertised coefficient-border model is a fixed affine coefficient
space. Its slot projection is an actual coordinate reindexing and commutes
with every affine vanishing-polynomial test. -/

namespace Paper7.BalancedFactors

open Finset MvPolynomial EuclideanCuts
open scoped BigOperators

variable {V E A B K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Field K]

abbrev Exponents (G : Type) (d : ℕ) := {m : G →₀ ℕ // m.degree=d}
abbrev AffineLeaf (G K : Type) [CommRing K] := {P : Poly G K // P.totalDegree≤1}

def coefficients {G : Type} (d : ℕ) (P : Poly G K) : Exponents G d → K := fun m => coeff m.1 P

/-- All fixed-degree coefficient vectors of actual SLPs of at most `N`
registers with freely chosen affine polynomial leaves and field constants. -/
def outputs (G K : Type) [Field K] (d N : ℕ) : Set (Exponents G d → K) :=
  {T | ∃ (n : ℕ) (_ : n≤N) (prog : SLP (AffineLeaf G K) K n) (out : Fin n),
    T=coefficients d (values prog Subtype.val out)}

noncomputable def slotIndex (p : E → Bool → V) (q : E → ℕ) (x : Labels q) :
    Exponents (SlotVar p q) (Fintype.card V) :=
  ⟨selection (chosen p q x) univ,by rw [selection_degree,Finset.card_univ]⟩

/-- A coordinate projection preserves Zariski closure. The polynomial cutting
out its inverse image is obtained by substitution of the coordinate indices. -/
theorem border_reindex {A B K : Type*} [Field K] (f : A → B)
    (S : Set (B → K)) (U : Set (A → K)) (T : B → K)
    (maps : ∀ t∈S,t ∘ f ∈ U) (h : Border S T) : Border U (T ∘ f) := by
  intro g hg
  rw [← MvPolynomial.eval_rename]
  exact h (MvPolynomial.rename f g) (fun z hz => by rw [MvPolynomial.eval_rename]; exact hg _ (maps z hz))

/-- Degree-component border circuits land in the closure of sums, even if the
summand tensors and rank decompositions have no individual limit. -/
theorem circuit_border (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e,1≤q e) (hd : 2≤Fintype.card V)
    (N : ℕ) (T : Exponents (SlotVar p q) (Fintype.card V) → K)
    (hT : Border (outputs (SlotVar p q) K (Fintype.card V) N) T) :
    Border (sumClass p q (fun U : eligible V (Fintype.card V) => color U.1) (fun _ => N))
      (T ∘ slotIndex p q) := by
  apply border_reindex _ _ _ _ _ hT
  rintro _ ⟨n,hn,prog,out,rfl⟩
  let P := values prog Subtype.val out
  have he : coefficients (Fintype.card V) P ∘ slotIndex p q =
      coefficientTensor p q (homogeneousComponent (Fintype.card V) P) := by
    funext x
    simp only [coefficients,Function.comp_apply,slotIndex,coefficientTensor,coeff_homogeneousComponent,
      selection_degree,Finset.card_univ,if_true]
  rw [show coefficients (Fintype.card V) (values prog Subtype.val out) ∘ slotIndex p q = _ from he]
  obtain ⟨Y,hY,ht⟩ := circuit_sums p q hq hd prog Subtype.val Subtype.property out
  exact ⟨Y,fun j => (hY j).trans hn,ht⟩

/-- Full weighted Euclidean bound for every price-certified coefficient target
of an actual size-bounded degree-component border circuit. -/
theorem priced_circuit {δ : ℝ} (system : Prices E K δ) (hdlt : 0<δ)
    (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e,1≤q e) (hW : 0<∑ e,logDim (q e))
    (hd : 2≤Fintype.card V) (N : ℕ) (hN : 1≤N)
    (T : Exponents (SlotVar p q) (Fintype.card V) → K) (ε : ℝ)
    (high : (2:ℝ)^((2*(∑ e,logDim (q e))-ε)/δ) ≤ system.value q (T ∘ slotIndex p q))
    (hT : Border (outputs (SlotVar p q) K (Fintype.card V) N) T) :
    (2:ℝ)^(-ε/δ) ≤ ∑ U : eligible V (Fintype.card V), deficit (magnitude p (color U.1)
      (fun e => logDim (q e))) (logDim N) (∑ e,logDim (q e)) δ :=
  border_inequality system hdlt p q hq hW _ _ (fun _ => hN) _ ε high (circuit_border p q hq hd N T hT)

#print axioms border_reindex
#print axioms circuit_border
#print axioms priced_circuit

end Paper7.BalancedFactors
