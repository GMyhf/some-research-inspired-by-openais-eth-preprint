import Paper7.AlgebraSmithObservation

/-! The unweighted closed count of three fragments with fresh disjoint
witnesses. Test indices are chosen independently. Products are proved at
the natural-number level before any scalar reduction or Smith calculation. -/

namespace Paper7.Filtered

open scoped BigOperators Matrix

noncomputable def witnessCount {X : Type*} [Fintype X] (P : X → Prop) : ℕ := Nat.card {x // P x}

noncomputable def countMatrix {I J X : Type*} [Fintype X] (P : I → J → X → Prop) : Matrix I J ℕ :=
  fun i j => witnessCount (P i j)

private def witnessProduct {X Y Z : Type*} (P : X → Prop) (Q : Y → Prop) (R : Z → Prop) :
    {w : X×Y×Z // P w.1 ∧ Q w.2.1 ∧ R w.2.2} ≃ {x // P x} × {y // Q y} × {z // R z} where
  toFun w := (⟨w.1.1,w.2.1⟩,⟨w.1.2.1,w.2.2.1⟩,⟨w.1.2.2,w.2.2.2⟩)
  invFun w := ⟨(w.1.1,w.2.1.1,w.2.2.1),w.1.2,w.2.1.2,w.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The witness types can be the Boolean valuations of fresh CNF internal
variables. Internal clauses enter through their actual truth predicates. -/
theorem closed_count_product {I J A B X Y Z : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype Z]
    (left : I→ A→ X→Prop) (body : A→B→Y→Prop) (right : J→B→Z→Prop) :
    (fun i j => ∑ a, ∑ b, witnessCount (fun w : X×Y×Z => left i a w.1 ∧ body a b w.2.1 ∧ right j b w.2.2)) =
      countMatrix left * countMatrix body * (countMatrix right)ᵀ := by
  classical
  ext i j
  change (∑a, ∑b, Nat.card {w : X×Y×Z // left i a w.1 ∧ body a b w.2.1 ∧ right j b w.2.2}) = _
  simp only [Nat.card_congr (witnessProduct _ _ _),Nat.card_prod,Matrix.mul_apply,Matrix.transpose_apply,
    countMatrix,witnessCount,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => (Nat.mul_assoc _ _ _).symm))

private theorem pin_matrix {D : Type*} [Fintype D] [DecidableEq D] :
      countMatrix (fun i j : D => fun _ : Unit => j=i) = (1 : Matrix D D ℕ) := by
  ext i j
  by_cases hh : i=j <;> simp [countMatrix,witnessCount,hh,Matrix.one_apply,Ne.symm]

theorem pinned_environment {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {X : Type*} [Fintype X] (body : A→B→X→Prop) (a : A) (b : B) :
    (∑ i : A, ∑ j : B, witnessCount
      (fun z : Unit×X×Unit => i=a ∧ body i j z.2.1 ∧ j=b))=witnessCount (body a b) := by
  classical
  have h := closed_count_product (fun (a i : A) (_ : Unit) => i=a) body
    (fun (b j : B) (_ : Unit) => j=b)
  rw [pin_matrix (D:=A),pin_matrix (D:=B),Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one] at h
  exact congrFun (congrFun h a) b

#print axioms closed_count_product
#print axioms pinned_environment

end Paper7.Filtered
