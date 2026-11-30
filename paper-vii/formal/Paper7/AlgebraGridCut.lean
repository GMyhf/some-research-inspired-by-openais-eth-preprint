import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Fin

/-! Balanced cuts of the ordinary square grid. Horizontal and vertical
edges are actual adjacent vertices of finite rows and columns. -/

namespace Paper7.Grid

abbrev Vertex (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Edge (n : ℕ) := (Fin (n+1) × Fin n) ⊕ (Fin n × Fin (n+1))

def source {n : ℕ} : Edge n → Vertex n
  | .inl (i,j) => (i,j.castSucc)
  | .inr (i,j) => (i.castSucc,j)

def target {n : ℕ} : Edge n → Vertex n
  | .inl (i,j) => (i,j.succ)
  | .inr (i,j) => (i.succ,j)

def Crossing {n : ℕ} (c : Vertex n → Bool) := {e : Edge n // c (source e) ≠ c (target e)}

private theorem adjacent_change {n : ℕ} (f : Fin (n+1) → Bool) {a b : Fin (n+1)}
    (h : f a ≠ f b) : ∃ j : Fin n, f j.castSucc ≠ f j.succ := by
  by_contra! hn
  have he (i : Fin (n+1)) : f 0=f i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (hn j)
  exact h ((he a).symm.trans (he b))

/-- Finite block colors with both classes occupying at least one third
have ceiling(r/3) genuinely crossing nearest-neighbor grid edges. -/
theorem grid_balanced_cut {n : ℕ} (c : Vertex n → Bool)
    (bal : ∀ b : Bool, (n+1)^2 ≤ 3*Nat.card {v : Vertex n // c v=b}) :
    (n+1) ⌈/⌉ 3 ≤ Nat.card (Crossing c) := by
  classical
  let Mix := {i : Fin (n+1) // ∃ j k, c (i,j) ≠ c (i,k)}
  haveI : Finite (Crossing c) := inferInstanceAs (Finite {e : Edge n // c (source e) ≠ c (target e)})
  have hrow (i : Mix) : ∃ j : Fin n, c (i.1,j.castSucc) ≠ c (i.1,j.succ) := by
    obtain ⟨a,b,hab⟩ := i.2
    exact adjacent_change (fun j => c (i.1,j)) hab
  choose hr hhr using hrow
  have hm : Nat.card Mix ≤ Nat.card (Crossing c) := by
    apply Nat.card_le_card_of_injective (fun i : Mix =>
      (⟨.inl (i.1,hr i),hhr i⟩ : Crossing c))
    intro a b h
    apply Subtype.ext
    exact congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h))
  apply (ceilDiv_le_iff_le_mul (by decide : 0<3)).mpr
  by_cases enough : n+1 ≤ 3*Nat.card Mix
  · exact enough.trans (Nat.mul_le_mul_left _ hm)
  have full (b : Bool) : ∃ i : Fin (n+1), ∀ j, c (i,j)=b := by
    by_contra! hh
    have marked (v : {v : Vertex n // c v=b}) : ∃ j k, c (v.1.1,j) ≠ c (v.1.1,k) := by
      obtain ⟨k,hk⟩ := hh v.1.1
      exact ⟨v.1.2,k,fun h => hk (h.symm.trans v.2)⟩
    let f (v : {v : Vertex n // c v=b}) : Mix × Fin (n+1) := (⟨v.1.1,marked v⟩,v.1.2)
    have hin : Function.Injective f := by
      intro v w hv
      apply Subtype.ext
      exact Prod.ext (congrArg (fun z : Mix×Fin (n+1) => z.1.1) hv) (congrArg (fun z : Mix×Fin (n+1) => z.2) hv)
    have hsize := Nat.card_le_card_of_injective f hin
    rw [Nat.card_prod,Nat.card_fin] at hsize
    have hsmall := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge enough) (by omega : 0<n+1)
    have hbig := (bal b).trans (Nat.mul_le_mul_left 3 hsize)
    rw [pow_two,← Nat.mul_assoc] at hbig
    exact hsmall.not_ge hbig
  obtain ⟨i,hi⟩ := full true
  obtain ⟨j,hj⟩ := full false
  have hcol (k : Fin (n+1)) : ∃ z : Fin n, c (z.castSucc,k) ≠ c (z.succ,k) :=
    adjacent_change (a:=i) (b:=j) (fun x => c (x,k)) (by simp [hi k,hj k])
  choose hc hhc using hcol
  have he : n+1 ≤ Nat.card (Crossing c) := by
    rw [← Nat.card_fin (n+1)]
    apply Nat.card_le_card_of_injective (fun k : Fin (n+1) =>
      (⟨.inr (hc k,k),hhc k⟩ : Crossing c))
    intro a b h
    exact congrArg Prod.snd (Sum.inr.inj (congrArg Subtype.val h))
  omega

#print axioms grid_balanced_cut

end Paper7.Grid
