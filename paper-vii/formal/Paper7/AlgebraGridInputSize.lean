import Paper7.AlgebraGridEncoding

/-! The number of actual independent scalar input weights in the square
grid. Each distinct incident end supplies exactly one label coordinate. -/

namespace Paper7.Grid

open GraphTensor
open scoped BigOperators

abbrev Incident (n : ℕ) (v : Vertex n) := {p : Edge n × Bool // ends p.1 p.2=v}

private def axis {n : ℕ} : Edge n → Bool
  | .inl _ => false
  | .inr _ => true

private theorem edge_from_end {n : ℕ} {e f : Edge n} (s : Bool) (ha : axis e=axis f)
    (he : ends e s=ends f s) : e=f := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> rcases f with ⟨a,b⟩ | ⟨a,b⟩ <;> cases s <;>
    simp_all [axis,ends,source,target,Prod.ext_iff]

theorem degree_at_most_four (n : ℕ) (v : Vertex n) : Nat.card (Incident n v) ≤ 4 := by
  let dir (z : Incident n v) := (axis z.1.1,z.1.2)
  have hin : Function.Injective dir := by
    intro x y h
    have he : x.1.2=y.1.2 := congrArg (fun z : Bool×Bool => z.2) h
    have hs : ends x.1.1 x.1.2 = ends y.1.1 x.1.2 := x.2.trans (he ▸ y.2).symm
    exact Subtype.ext (Prod.ext (edge_from_end _ (congrArg (fun z : Bool×Bool => z.1) h) hs) he)
  exact (Nat.card_le_card_of_injective dir hin).trans_eq (by simp [Nat.card_eq_fintype_card])

private def slotIncident (n Q : ℕ) (v : Vertex n) : VertexSlot n Q v ≃ (Incident n v → Fin Q) where
  toFun f z := f z.1.1 z.1.2 z.2
  invFun f e b h := f ⟨(e,b),h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem slot_card (n Q : ℕ) (v : Vertex n) :
    Fintype.card (VertexSlot n Q v)=Q^Nat.card (Incident n v) := by
  classical
  rw [← Nat.card_eq_fintype_card,Nat.card_congr (slotIncident n Q v),Nat.card_fun,Nat.card_fin]

private theorem widths_sum {m : ℕ} (f : Fin m → ℕ) : (widths f).sum = ∑ i, f i := by
  induction m with
  | zero => simp [widths]
  | succ m ih => simp [widths,Fin.sum_univ_succ,ih]

theorem grid_input_size (n Q : ℕ) (hQ : 0<Q) :
    (n+1)^2 ≤ (slotSizes n Q).sum ∧ (slotSizes n Q).sum ≤ (n+1)^2*Q^4 := by
  classical
  rw [slotSizes,widths_sum]
  constructor
  · calc
      _ = ∑ _ : Fin ((n+1)^2), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by rw [slot_card]; exact Nat.pow_pos hQ)
  · calc
      _ ≤ ∑ _ : Fin ((n+1)^2), Q^4 := Finset.sum_le_sum (fun i _ => by
        rw [slot_card]; exact Nat.pow_le_pow_right hQ (degree_at_most_four n _))
      _ = _ := by simp

#print axioms degree_at_most_four
#print axioms slot_card
#print axioms grid_input_size

end Paper7.Grid
