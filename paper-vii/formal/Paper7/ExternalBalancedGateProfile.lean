import Paper7.ExternalBalancedGateTape
import Mathlib.Data.Finset.Sort

/-! Count the actually retained registers of each degree. A vanishing left
factor or its vanishing accumulated multiplier removes a register from that
grade. An already homogeneous register can appear in at most one grade. -/

noncomputable section

namespace Paper7.BalancedFactors.Profiles

open scoped BigOperators

/-- The exact product collection at degree `j` has `m j` elements. There
is no padding in this representation, even if an entire grade is absent. -/
structure Collection (d : ℕ) (G K : Type) [Field K] (m : mid d → ℕ) where
  left : (j : mid d) → Fin (m j) → Poly G K
  right : (j : mid d) → Fin (m j) → Poly G K
  left_degree : ∀ j i, (left j i).IsHomogeneous j.val.val
  right_degree : ∀ j i, (right j i).IsHomogeneous (d - j.val.val)

namespace Collection

variable {d : ℕ} {G K : Type} [Field K] {m : mid d → ℕ} (C : Collection d G K m)

def polynomial := ∑ z : (j : mid d) × Fin (m j), C.left z.1 z.2 * C.right z.1 z.2

end Collection

end Paper7.BalancedFactors.Profiles

namespace Paper7.BalancedFactors.Profiles.Gates

open Finset MvPolynomial SharedCircuit Reverse
open scoped BigOperators Classical

variable {I G K : Type} [Field K] {n d : ℕ} (p : SLP I K n) (x : I → Poly G K) (out : Fin n)

def outputGrade (d : ℕ) (hd : 2 ≤ d) : Grade d := .inr ⟨⟨d,by omega⟩,by change 2*d < 3*d; omega⟩

def accumulated (hd : 2 ≤ d) :=
  sweep (compile d x p) (Pi.single (out,outputGrade d hd) (1 : Poly G K))

def multiplier (hd : 2 ≤ d) (i : Fin n) (j : mid d) :=
  homogeneousComponent (d - j.val.val) (accumulated p x out hd (i,Sum.inl j))

theorem decomposition (hd : 2 ≤ d) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    homogeneousComponent d (values p x out) = ∑ i, ∑ j : mid d,
      factor d p x (i,j) * multiplier p x out hd i j := by
  have law := sweep_preserves (compile d x p) (compile_valid d hd x hx p)
    (Pi.single (out,outputGrade d hd) (1 : Poly G K))
  have inactive (i : Fin n) (j : High d) : accumulated p x out hd (i,Sum.inr j) = 0 :=
    sweep_stops _ _ _ (stops_high d x p i j)
  change form (entries (compile d x p)) (Pi.single (out,outputGrade d hd) 1) =
    form (entries (compile d x p)) (accumulated p x out hd) at law
  rw [form_point,mul_one,entries_compile,form_apply,Fintype.sum_prod_type] at law
  simp only [Fintype.sum_sum_type, inactive, mul_zero, sum_const_zero, add_zero] at law
  change homogeneousComponent d (values p x out) = ∑ i, ∑ j : mid d,
    factor d p x (i,j) * accumulated p x out hd (i,Sum.inl j) at law
  have h := congrArg (homogeneousComponent d) law
  rw [homogeneousComponent_of_mem (m := d) (homogeneousComponent_mem d _), if_pos rfl] at h
  rw [h,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  exact projected_product (by have h := j.val.isLt; omega) _ _ (homogeneousComponent_isHomogeneous ..)

def retained (hd : 2 ≤ d) (j : mid d) : Finset (Fin n) :=
  univ.filter fun i => factor d p x (i,j) ≠ 0 ∧ multiplier p x out hd i j ≠ 0

def count (hd : 2 ≤ d) (j : mid d) : ℕ := (retained p x out hd j).card

theorem count_le (hd : 2 ≤ d) (j : mid d) : count p x out hd j ≤ n := by
  simpa only [count,card_univ,Fintype.card_fin] using (card_le_card (subset_univ (retained p x out hd j)))

theorem total_count (hd : 2 ≤ d) : ∑ j, count p x out hd j ≤ n * (d+1) := by
  calc
    _ ≤ ∑ _ : mid d, n := sum_le_sum fun j _ => count_le p x out hd j
    _ = n * Fintype.card (mid d) := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using Fintype.card_le_of_injective (fun j : mid d => j.val) Subtype.val_injective)

/-- Original register order inside a degree group, after removing zero terms. -/
def index (hd : 2 ≤ d) (j : mid d) : Fin (count p x out hd j) ≃ retained p x out hd j :=
  ((retained p x out hd j).orderIsoOfFin rfl).toEquiv

def collection (hd : 2 ≤ d) : Collection d G K (count p x out hd) where
  left j i := factor d p x ((index p x out hd j i).val,j)
  right j i := multiplier p x out hd (index p x out hd j i).val j
  left_degree _ _ := homogeneousComponent_isHomogeneous ..
  right_degree _ _ := homogeneousComponent_isHomogeneous ..

theorem collection_value (hd : 2 ≤ d) (hx : ∀ a, (x a).totalDegree ≤ 1) :
    (collection p x out hd).polynomial = homogeneousComponent d (values p x out) := by
  rw [decomposition p x out hd hx,Collection.polynomial,Fintype.sum_sigma]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  let f (i : Fin n) := factor d p x (i,j) * multiplier p x out hd i j
  change (∑ i, f (index p x out hd j i).val) = ∑ i, f i
  rw [(index p x out hd j).sum_comp (fun i => f i.val), univ_eq_attach, sum_attach]
  apply sum_subset (subset_univ _)
  intro i _ hi
  simp only [retained,mem_filter,mem_univ,true_and,not_and_or,not_not] at hi
  rcases hi with h | h <;> simp [f,h]

/-- For an already homogeneous source, each retained register occurs at its
own grade only. This charges the original number of registers, regardless of fanout. -/
theorem homogeneous_total_on (hd : 2 ≤ d) (originalGrade : Fin n → ℕ)
    (homogeneous : ∀ i, (values p x i).IsHomogeneous (originalGrade i)) (S : Finset (Fin n))
    (inside : ∀ j, retained p x out hd j ⊆ S) :
    ∑ j, count p x out hd j ≤ S.card := by
  have key (j : mid d) (i : retained p x out hd j) : j.val.val = originalGrade i.val := by
    by_contra ne
    have nonzero := (mem_filter.mp i.property).2.1
    apply nonzero
    exact (homogeneousComponent_of_mem (m := j.val.val) (homogeneous i.val)).trans (if_neg ne)
  let forget : ((j : mid d) × retained p x out hd j) → S := fun z => ⟨z.2.val,inside z.1 z.2.property⟩
  have inj : Function.Injective forget := by
    rintro ⟨j,i⟩ ⟨k,a⟩ h
    have sameIndex : i.val = a.val := congrArg Subtype.val h
    have same : j = k := Subtype.ext (Fin.ext ((key j i).trans ((congrArg originalGrade sameIndex).trans (key k a).symm)))
    subst k
    exact congrArg (Sigma.mk j) (Subtype.ext sameIndex)
  simpa [count,Fintype.card_sigma] using Fintype.card_le_of_injective forget inj


theorem homogeneous_total (hd : 2 ≤ d) (originalGrade : Fin n → ℕ)
    (homogeneous : ∀ i, (values p x i).IsHomogeneous (originalGrade i)) :
    ∑ j, count p x out hd j ≤ n := by
  simpa using homogeneous_total_on p x out hd originalGrade homogeneous univ (fun j => subset_univ _)

#print axioms homogeneous_total_on

#print axioms decomposition
#print axioms total_count
#print axioms collection_value
#print axioms homogeneous_total

end Paper7.BalancedFactors.Profiles.Gates
