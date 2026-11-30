import Paper7.SharedCircuit
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases

/-! The actual forward support and reverse context passes for a shared
feature DAG. Both occurrences of a binary gate are retained, and demands
from different parents are joined before a register is processed. -/

namespace Paper7.FeatureContexts

open SharedCircuit

variable {B : Type*} [DecidableEq B]

inductive Gate (B : Type*) (n : ℕ) where
  | constant
  | input (i : B)
  | affine (a b : Fin n)
  | bilinear (a b : Fin n)

def Gate.support {n : ℕ} (g : Gate B n) (old : Fin n → Finset B) : Finset B :=
  match g with
  | .constant => ∅
  | .input i => {i}
  | .affine a b | .bilinear a b => old a ∪ old b

def supports {n : ℕ} (p : Program (Gate B) n) : Fin n → Finset B :=
  p.run Gate.support

def Gate.parents {n : ℕ} : Gate B n → Finset (Fin n)
  | .constant | .input _ => ∅
  | .affine a b | .bilinear a b => {a,b}

def Gate.overlap {n : ℕ} (g : Gate B n) (old : Fin n → Finset B) : Finset B :=
  match g with
  | .bilinear a b => old a ∩ old b
  | _ => ∅

def Gate.edge {n : ℕ} (g : Gate B n) (old : Fin n → Finset B)
    (C : Finset B) (a : Fin n) : Finset B :=
  if a ∈ g.parents then (C ∩ old a) ∪ g.overlap old else ∅

theorem Gate.overlap_subset {n : ℕ} (g : Gate B n) (old : Fin n → Finset B)
    {a : Fin n} (ha : a ∈ g.parents) : g.overlap old ⊆ old a := by
  cases g with
  | constant => simp [parents] at ha
  | input i => simp [parents] at ha
  | affine i j => simp [overlap]
  | bilinear i j =>
    simp only [parents,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.inter_subset_left
    · exact Finset.inter_subset_right

theorem Gate.edge_subset {n : ℕ} (g : Gate B n) (old : Fin n → Finset B)
    (C : Finset B) (a : Fin n) : g.edge old C a ⊆ old a := by
  unfold edge
  split_ifs with ha
  · exact Finset.union_subset Finset.inter_subset_right (g.overlap_subset old ha)
  · exact Finset.empty_subset _

def propagate {n : ℕ} (g : Gate B n) (old : Fin n → Finset B)
    (demand : Fin (n+1) → Finset B) : Fin n → Finset B :=
  fun a => demand a.succ ∪ g.edge old (demand 0) a

/-- A reverse topological pass. The newest register has no unprocessed
parent, and all of its incoming demands are propagated before the recursion. -/
def contexts : {n : ℕ} → (p : Program (Gate B) n) →
    (Fin n → Finset B) → Fin n → Finset B
  | _, .empty, _ => Fin.elim0
  | _, .push p g, demand =>
    Fin.cases (demand 0) (contexts p (propagate g (supports p) demand))

def Valid : {n : ℕ} → (p : Program (Gate B) n) → (Fin n → Finset B) → Prop
  | _, .empty, _ => True
  | _, .push p g, C =>
    Valid p (fun a => C a.succ) ∧ ∀ a, g.edge (supports p) (C 0) a ⊆ C a.succ

theorem demand_subset {n : ℕ} (p : Program (Gate B) n)
    (demand : Fin n → Finset B) (a : Fin n) : demand a ⊆ contexts p demand a := by
  induction p with
  | empty => exact a.elim0
  | push p g ih =>
    refine Fin.cases (Finset.Subset.refl _) (fun k => ?_) a
    exact Finset.Subset.trans Finset.subset_union_left
      (ih (propagate g (supports p) demand) k)

theorem contexts_valid {n : ℕ} (p : Program (Gate B) n)
    (demand : Fin n → Finset B) : Valid p (contexts p demand) := by
  induction p with
  | empty => trivial
  | push p g ih =>
    refine ⟨ih (propagate g (supports p) demand),fun a => ?_⟩
    exact Finset.Subset.trans Finset.subset_union_right
      (demand_subset p (propagate g (supports p) demand) a)

theorem contexts_subset_support {n : ℕ} (p : Program (Gate B) n)
    (demand : Fin n → Finset B) (hd : ∀ a, demand a ⊆ supports p a) :
    ∀ a, contexts p demand a ⊆ supports p a := by
  induction p with
  | empty => intro a; exact a.elim0
  | push p g ih =>
    have hp (a : Fin _) : propagate g (supports p) demand a ⊆ supports p a :=
      Finset.union_subset (hd a.succ) (g.edge_subset _ _ a)
    intro a
    exact Fin.cases (hd 0) (ih (propagate g (supports p) demand) hp) a

def emptyContexts {n : ℕ} (p : Program (Gate B) n) : Fin n → Finset B :=
  contexts p (fun _ => ∅)

theorem emptyContexts_valid {n : ℕ} (p : Program (Gate B) n) :
    Valid p (emptyContexts p) := contexts_valid p _

theorem emptyContexts_subset {n : ℕ} (p : Program (Gate B) n) (a : Fin n) :
    emptyContexts p a ⊆ supports p a :=
  contexts_subset_support p _ (fun _ => Finset.empty_subset _) a

theorem output_context_empty {n : ℕ} (p : Program (Gate B) n) (g : Gate B n) :
    emptyContexts (.push p g) 0=∅ := rfl

def overlaps : {n : ℕ} → (p : Program (Gate B) n) → Fin n → Finset B
  | _, .empty => Fin.elim0
  | _, .push p g => Fin.cases (g.overlap (supports p)) (overlaps p)

def width {n : ℕ} (p : Program (Gate B) n) : ℕ :=
  Finset.univ.sup (fun a => (emptyContexts p a ∪ overlaps p a).card)

theorem context_union_le_width {n : ℕ} (p : Program (Gate B) n) (a : Fin n) :
    (emptyContexts p a ∪ overlaps p a).card≤width p := by
  exact Finset.le_sup (f:=fun a => (emptyContexts p a ∪ overlaps p a).card)
    (Finset.mem_univ a)

theorem context_le_width {n : ℕ} (p : Program (Gate B) n) (a : Fin n) :
    (emptyContexts p a).card≤width p :=
  (Finset.card_le_card Finset.subset_union_left).trans (context_union_le_width p a)

theorem width_le_pins [Fintype B] {n : ℕ} (p : Program (Gate B) n) :
    width p≤Fintype.card B := by
  exact Finset.sup_le fun _ _ => Finset.card_le_univ _

#print axioms contexts_valid
#print axioms contexts_subset_support
#print axioms output_context_empty
#print axioms context_union_le_width

end Paper7.FeatureContexts
