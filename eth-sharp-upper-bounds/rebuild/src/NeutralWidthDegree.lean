import NeutralWidthPadding

namespace SharpETH.Compact.NeutralPadding
open scoped BigOperators

def extendEnds {E V : Type} {k : Nat} (f : E → V) : E ⊕ Fin k → V ⊕ Fin k :=
  Sum.elim (Sum.inl ∘ f) Sum.inr

def arity {E V : Type} [Fintype E] [DecidableEq V] (φ : E → V) (v : V) :=
  ∑ e, if φ e=v then (1 : Nat) else 0

theorem old_arity {E V : Type} [Fintype E] [DecidableEq V] (φ : E→V) (k : Nat) (v : V) :
    arity (extendEnds (k:=k) φ) (Sum.inl v)=arity φ v := by
  unfold arity
  rw [Fintype.sum_sum_type]
  simp [extendEnds]

theorem leaf_arity {E V : Type} [Fintype E] [DecidableEq V] (φ : E→V) {k : Nat} (x : Fin k) :
    arity (extendEnds φ) (Sum.inr x)=1 := by
  unfold arity
  rw [Fintype.sum_sum_type]
  simp [extendEnds]

theorem padded_degree {E V : Type} [Fintype E] [DecidableEq V]
    (φ : E→V) (k Δ : Nat) (bound : ∀v,arity φ v≤Δ) :
    ∀ j, arity (extendEnds (k:=k) φ) j≤max Δ 1 := by
  intro j
  cases j with
  | inl v => rw [old_arity];exact (bound v).trans (le_max_left ..)
  | inr x => rw [leaf_arity];exact le_max_right ..

#print axioms old_arity
#print axioms leaf_arity
#print axioms padded_degree
end SharpETH.Compact.NeutralPadding