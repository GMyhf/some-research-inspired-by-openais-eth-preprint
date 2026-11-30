import Paper7.AlgebraBalancedCollect
import Paper7.AlgebraEuclideanPrice

/-! Grouping squarefree coefficient arrays on true vertex slots, with the
cut rank verified by explicit matrices at the separate half-edge terminals. -/

namespace Paper7.BalancedFactors

open Finset MvPolynomial EuclideanCuts
open scoped BigOperators Matrix

variable {V E I K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Field K]

abbrev SlotVar (p : E → Bool → V) (q : E → ℕ) := (v : V) × Local q p v

def chosen (p : E → Bool → V) (q : E → ℕ) (x : Labels q) : V ↪ SlotVar p q where
  toFun v := ⟨v,fun e b _ => x e b⟩
  inj' := fun _ _ h => congrArg Sigma.fst h

noncomputable def coefficientTensor (p : E → Bool → V) (q : E → ℕ) (P : Poly (SlotVar p q) K) : Tensor q K :=
  fun x => coeff (selection (chosen p q x) Finset.univ) P

def color (U : Finset V) (v : V) : Bool := decide (v∈U)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The selected variable of a vertex depends only on the labels incident with that vertex. -/
theorem chosen_local (p : E → Bool → V) (q : E → ℕ) (x y : Labels q) (v : V)
    (h : ∀ e b,p e b=v → x e b=y e b) : chosen p q x v=chosen p q y v := by
  have he : (fun e b (_ : p e b=v) => x e b)=(fun e b (_ : p e b=v) => y e b) := by
    funext e b hr; exact h e b hr
  exact congrArg (Sigma.mk v) he

omit [Fintype E] [DecidableEq E] in
private theorem side_local (p : E → Bool → V) (q : E → ℕ) (U : Finset V)
    (l l' : Local q (cutOwner p (color U)) true) (r r' : Local q (cutOwner p (color U)) false) :
    selection (chosen p q (splitLabels q _ l r)) U=selection (chosen p q (splitLabels q _ l r')) U ∧
    selection (chosen p q (splitLabels q _ l r)) Uᶜ=selection (chosen p q (splitLabels q _ l' r)) Uᶜ := by
  constructor
  · apply selection_congr; intro v hv
    apply chosen_local; intro e b heb
    have hh : cutOwner p (color U) e b=true := by simp [cutOwner,color,heb,hv]
    simp only [splitLabels,hh,dif_pos]
  · apply selection_congr; intro v hv
    apply chosen_local; intro e b heb
    have hh : ¬cutOwner p (color U) e b=true := by simp [cutOwner,color,heb,mem_compl.mp hv]
    simp [splitLabels,hh]

/-- The grouped summand for `U` has rank at most the number of original registers.
Each row vector and each column vector only uses the labels on its own side. -/
theorem term_rank {n : ℕ} (p : E → Bool → V) (q : E → ℕ) (hq : ∀e,1≤q e) (U : Finset V)
    (P Q : Fin n → Poly (SlotVar p q) K) :
    (cutMatrix q (cutOwner p (color U)) (fun x => ∑ i,coeff (selection (chosen p q x) U) (P i)*
      coeff (selection (chosen p q x) Uᶜ) (Q i))).rank≤n := by
  classical
  let o := cutOwner p (color U)
  let l₀ : Local q o true := fun e _ _ => ⟨0,hq e⟩
  let r₀ : Local q o false := fun e _ _ => ⟨0,hq e⟩
  let L : Matrix (Local q o true) (Fin n) K := fun l i => coeff (selection (chosen p q (splitLabels q o l r₀)) U) (P i)
  let B : Matrix (Fin n) (Local q o false) K := fun i r => coeff (selection (chosen p q (splitLabels q o l₀ r)) Uᶜ) (Q i)
  have hmat : cutMatrix q o (fun x => ∑ i,coeff (selection (chosen p q x) U) (P i)*
        coeff (selection (chosen p q x) Uᶜ) (Q i))=L*B := by
    ext l r
    have he := side_local p q U l l₀ r r₀
    simp only [cutMatrix,Matrix.mul_apply,L,B,he.1,he.2,o]
  rw [hmat]
  simpa using (Matrix.rank_mul_le_left L B).trans L.rank_le_card_width

/-- Actual circuit output lies in the fixed ordinary sum class (one tensor
per balanced vertex coloring). The bound is `n` for each cut. -/
theorem circuit_sums {n : ℕ} (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e,1≤q e)
    (hd : 2≤Fintype.card V) (prog : SLP I K n) (x : I → Poly (SlotVar p q) K)
    (hx : ∀i,(x i).totalDegree≤1) (out : Fin n) :
    coefficientTensor p q (homogeneousComponent (Fintype.card V) (values prog x out)) ∈
      sumClass p q (fun U : eligible V (Fintype.card V) => color U.1) (fun _ => n) := by
  classical
  let d := Fintype.card V
  obtain ⟨Q,hgr,he,_⟩ := balanced_decomposition d hd prog x hx out
  let B := factor d prog x
  let Y (U : eligible V d) : Tensor q K := fun z => ∑ i : Fin n,
    coeff (selection (chosen p q z) U.1) (B (i,grade U))*coeff (selection (chosen p q z) U.1ᶜ) (Q (i,grade U))
  refine ⟨Y,fun U => term_rank p q hq U.1 _ _,?_⟩
  funext z
  change coeff (selection (chosen p q z) univ) (homogeneousComponent d (values prog x out)) = _
  rw [he,Finset.sum_apply]
  exact collect (chosen p q z) Sigma.fst (fun _ => rfl) B Q fun j => (hgr j).1

#print axioms chosen_local
#print axioms term_rank
#print axioms circuit_sums

end Paper7.BalancedFactors
