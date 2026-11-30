import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! A triangular table over a finite ring injects a Cartesian product of
diagonal alphabets into the actual intermediate word. This argument works
with arbitrary zero divisors and arbitrary values above the diagonal. -/

namespace Paper7.AlgebraCapacity

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The value on pinned row and column inputs at a cut with `h` states. -/
def cutValue {ι κ : Type*} {h : ℕ} (L : ι → Fin h → R) (B : Fin h → κ → R)
    (i : ι) (j : κ) : R := ∑ s, L i s * B s j

private theorem apply_row {n h : ℕ} (L : Fin n → Fin h → R) (B : Fin h → Fin n → R)
    (x : Fin n → R) (i : Fin n) :
    (∑ s, L i s * (∑ j, B s j * x j)) = ∑ j, cutValue L B i j * x j := by
  simp only [Finset.mul_sum, cutValue, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Pick any local digit alphabets on which multiplication by their individual
diagonal values is injective. The code below adds the chosen multiples of
the actual columns, retaining only the cut-state vector. -/
theorem triangular_code_injective {n h : ℕ} (L : Fin n → Fin h → R)
    (B : Fin h → Fin n → R) (T : Fin n → Type*)
    (digit : (i : Fin n) → T i → R)
    (hupper : ∀ i j, j < i → cutValue L B i j = 0)
    (hdiag : ∀ i, Function.Injective (fun t : T i => cutValue L B i i * digit i t)) :
    Function.Injective (fun x : (i : Fin n) → T i =>
      fun s : Fin h => ∑ j, B s j * digit j (x j)) := by
  classical
  intro x y hxy
  by_contra hne
  let D := Finset.univ.filter (fun j : Fin n => x j ≠ y j)
  have hD : D.Nonempty := by
    by_contra hempty
    apply hne
    funext j
    by_contra hdiff
    exact hempty ⟨j, by simpa [D] using hdiff⟩
  let i := D.max' hD
  have hi : x i ≠ y i := (Finset.mem_filter.mp (D.max'_mem hD)).2
  have hequal : ∀ j, i < j → x j = y j := by
    intro j hij
    by_contra hj
    have hjD : j ∈ D := by simpa [D] using hj
    exact (not_le_of_gt hij) (D.le_max' j hjD)
  have hs := congrArg (fun v : Fin h → R => ∑ s, L i s * v s) hxy
  change (∑ s, L i s * ∑ j, B s j * digit j (x j)) =
      ∑ s, L i s * ∑ j, B s j * digit j (y j) at hs
  rw [apply_row, apply_row] at hs
  have hrest : (∑ j ∈ Finset.univ.erase i, cutValue L B i j * digit j (x j)) =
      ∑ j ∈ Finset.univ.erase i, cutValue L B i j * digit j (y j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
    · rw [hupper i j hlt, zero_mul, zero_mul]
    · rw [hequal j hgt]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hrest] at hs
  exact hi (hdiag i (add_left_cancel hs))

theorem triangular_alphabet_bound [Fintype R] {n h : ℕ} (L : Fin n → Fin h → R)
    (B : Fin h → Fin n → R) (T : Fin n → Type*) [∀ i, Fintype (T i)]
    (digit : (i : Fin n) → T i → R)
    (hupper : ∀ i j, j < i → cutValue L B i j = 0)
    (hdiag : ∀ i, Function.Injective (fun t : T i => cutValue L B i i * digit i t)) :
    (∏ i, Fintype.card (T i)) ≤ Fintype.card R ^ h := by
  classical
  simpa [Fintype.card_pi] using
    Fintype.card_le_of_injective _ (triangular_code_injective L B T digit hupper hdiag)

/-- Each principal ideal contributes its actual cardinality, including
nonunit deeply divisible diagonal values. -/
theorem triangular_principal_product [Fintype R] {n h : ℕ}
    (L : Fin n → Fin h → R) (B : Fin h → Fin n → R)
    (hupper : ∀ i j, j < i → cutValue L B i j = 0) :
    (∏ i, Nat.card (Set.range (fun c : R => cutValue L B i i * c))) ≤
      Fintype.card R ^ h := by
  classical
  let T (i : Fin n) := ↥(Set.range (fun c : R => cutValue L B i i * c))
  let digit := fun (i : Fin n) (t : T i) => t.property.choose
  have hs (i : Fin n) (t : T i) : cutValue L B i i * digit i t = t.val :=
    t.property.choose_spec
  letI (i : Fin n) : Fintype (T i) := Fintype.ofFinite _
  simpa only [T, Nat.card_eq_fintype_card] using
    triangular_alphabet_bound L B T digit hupper (fun i t u htu =>
      Subtype.ext <| (hs i t).symm.trans <| htu.trans (hs i u))

theorem triangular_nonzero_bound [Fintype R] {n h : ℕ} (L : Fin n → Fin h → R)
    (B : Fin h → Fin n → R) (hupper : ∀ i j, j < i → cutValue L B i j = 0)
    (hnz : ∀ i, cutValue L B i i ≠ 0) :
    2 ^ n ≤ Fintype.card R ^ h := by
  let digit := fun (_ : Fin n) (t : Bool) => if t then (1 : R) else 0
  apply le_trans _ (triangular_alphabet_bound L B (fun _ => Bool) digit hupper ?_)
  · simp
  · intro i a b hab
    cases a <;> cases b <;> simp_all [digit, eq_comm]

theorem triangular_unit_bound [Fintype R] [Nontrivial R] {n h : ℕ}
    (L : Fin n → Fin h → R) (B : Fin h → Fin n → R)
    (hupper : ∀ i j, j < i → cutValue L B i j = 0)
    (hdiag : ∀ i, IsUnit (cutValue L B i i)) : n ≤ h := by
  have hc := triangular_alphabet_bound L B (fun _ => R) (fun _ t => t) hupper
    (fun i => (hdiag i).mul_right_injective)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hc

#print axioms triangular_code_injective
#print axioms triangular_alphabet_bound
#print axioms triangular_principal_product
#print axioms triangular_nonzero_bound
#print axioms triangular_unit_bound

end Paper7.AlgebraCapacity
