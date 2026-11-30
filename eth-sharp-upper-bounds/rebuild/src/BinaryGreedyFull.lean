import BinaryGreedyProgress

namespace ETHSharpOuter.Greedy

section
variable {X : Type*} {m p : ℕ}

def nextResidual (vs : X → Fin m → Bool) (SATcount : ℕ)
    (h : Trial m p) (rs : List (Trial m p)) (F : Finset X) : Finset X :=
  let selected := firstMin (fun a => SATcount + residualScore F vs a) h rs
  F.filter (fun x => rowPass (vs x) selected)

def residualAt (vs : X → Fin m → Bool) (SATcount : ℕ)
    (h : Trial m p) (rs : List (Trial m p)) (initial : Finset X) : ℕ → Finset X
  | 0 => initial
  | r+1 => nextResidual vs SATcount h rs (residualAt vs SATcount h rs initial r)

theorem residualAt_sub (vs : X → Fin m → Bool) (SATcount : ℕ)
    (h : Trial m p) (rs : List (Trial m p)) (initial : Finset X) (r : ℕ) :
    residualAt vs SATcount h rs initial r ⊆ initial := by
  induction r with
  | zero => exact Finset.Subset.refl _
  | succ r ih => exact (Finset.filter_subset _ _).trans ih

theorem residual_ends_empty (n : ℕ) (np : 0 < n) (vs : X → Fin m → Bool) (pp : 0<p)
    (SATcount : ℕ) (h : Trial m p) (rs : List (Trial m p))
    (complete : ∀ a : Trial m p, a ∈ h :: rs)
    (initial : Finset X) (start : initial.card ≤ 2^n)
    (large : ∀ x ∈ initial, m ≤ p*Fintype.card {i : Fin m // vs x i = true}) :
    residualAt vs SATcount h rs initial (3*n) = ∅ := by
  let F := residualAt vs SATcount h rs initial
  apply Finset.card_eq_zero.mp
  change (F (3*n)).card=0
  apply eliminate_after_three_rounds_per_variable n np (fun j => (F j).card) start
  intro j _
  have sub := residualAt_sub vs SATcount h rs initial j
  have pg := binary_greedy_progress (F j) vs pp (fun x hx => large x (sub hx)) SATcount h rs complete
  let r := firstMin (fun a => SATcount + residualScore (F j) vs a) h rs
  have c : (F (j+1)).card = residualScore (F j) vs r := by
    unfold residualScore
    rw [←Finset.sum_filter]
    change _ = ∑ _x ∈ (F j).filter (fun x => rowPass (vs x) r), (1:ℕ)
    simp [F,residualAt,nextResidual,r]
  rw [c]
  exact pg

end

#print axioms residualAt_sub
#print axioms residual_ends_empty
end ETHSharpOuter.Greedy

