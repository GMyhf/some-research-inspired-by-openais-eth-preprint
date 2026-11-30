import Paper7.SharedCircuit
import Paper7.DegreeComponent
import Mathlib.RingTheory.Ideal.Operations

/-! A balanced product decomposition for the degree component of an actual
shared arithmetic DAG. Each register and admissible grade contributes exactly
one possible left factor, including with arbitrary reuse and subtraction. -/

namespace Paper7.BalancedFactors

open Finset MvPolynomial SharedCircuit
open scoped BigOperators

variable {I G R : Type*} [CommRing R]
abbrev Poly (G R : Type*) [CommRing R] := MvPolynomial G R
abbrev SLP (I R : Type*) (n : ℕ) := Program (ArithGate I R) n

def mid (d : ℕ) := {k : Fin (d+1) // d<3*k.val ∧ 3*k.val≤2*d}
instance (d : ℕ) : Fintype (mid d) := inferInstanceAs (Fintype {k : Fin (d+1) // d<3*k.val ∧ 3*k.val≤2*d})

noncomputable def values {n : ℕ} (p : SLP I R n) (x : I → Poly G R) : Fin n → Poly G R :=
  (p.mapConstants MvPolynomial.C).values x

noncomputable def factor {n : ℕ} (d : ℕ) (p : SLP I R n) (x : I → Poly G R) (j : Fin n × mid d) :=
  homogeneousComponent j.2.val.val (values p x j.1)

noncomputable def retained {n : ℕ} (d : ℕ) (p : SLP I R n) (x : I → Poly G R) : Ideal (Poly G R) :=
  Ideal.span (Set.range (factor d p x))

/-- Degree convolution in the genuine multivariate polynomial ring. -/
theorem product_component (k : ℕ) (P Q : Poly G R) :
    homogeneousComponent k (P*Q) = ∑ a ∈ Finset.antidiagonal k,
      homogeneousComponent a.1 P*homogeneousComponent a.2 Q := by
  rw [← DegreeComponent.scale_coefficient,map_mul,Polynomial.coeff_mul]
  simp only [DegreeComponent.scale_coefficient]

/-- Extracting degree `k` from a product with one homogeneous factor forces the
unique complementary degree in the other factor. -/
theorem projected_product {k j : ℕ} (hj : j≤k) (P Q : Poly G R) (hP : P.IsHomogeneous j) :
    homogeneousComponent k (P*Q)=P*homogeneousComponent (k-j) Q := by
  classical
  rw [product_component]
  rw [Finset.sum_eq_single (j,k-j)]
  · rw [homogeneousComponent_of_mem (m:=j) hP,if_pos rfl]
  · intro a ha hne
    have he : a.1+a.2=k := Finset.mem_antidiagonal.mp ha
    have hx : a.1≠j := by intro h; apply hne; exact Prod.ext h (by omega)
    rw [homogeneousComponent_of_mem (m:=a.1) hP,if_neg hx,zero_mul]
  · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr (by omega)))

/-- Only genuinely balanced register components generate the retained ideal.
At a product above the threshold at least one input component is large enough
to descend, even if both incoming wires refer to the same register. -/
theorem component_mem (d : ℕ) (hd : 2≤d) {n : ℕ} (p : SLP I R n) (x : I → Poly G R)
    (hx : ∀ a, (x a).totalDegree≤1) : ∀ i k, d<3*k → k≤d →
    homogeneousComponent k (values p x i) ∈ retained d p x := by
  induction p with
  | empty => intro i; exact Fin.elim0 i
  | @push n p g ih =>
    let P := Program.push p g
    let J := retained d P x
    have old (i : Fin n) : values P x i.succ=values p x i := rfl
    have extend : retained d p x ≤ J := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Ideal.subset_span ⟨(j.1.succ,j.2),rfl⟩
    have use (i : Fin n) (k : ℕ) (lo : d<3*k) (hi : k≤d) : homogeneousComponent k (values p x i)∈J :=
      extend (ih i k lo hi)
    intro i k lo hi
    change homogeneousComponent k (values P x i)∈J
    by_cases hmid : 3*k≤2*d
    · exact Ideal.subset_span ⟨(i,⟨⟨k,by omega⟩,lo,hmid⟩),rfl⟩
    have hk : 1<k := by omega
    cases i using Fin.cases with
    | succ i => exact use i k lo hi
    | zero =>
      change homogeneousComponent k (ArithGate.interpret x (g.mapConstants C) (values p x))∈J
      cases g with
      | input a =>
        change homogeneousComponent k (x a)∈J
        rw [homogeneousComponent_eq_zero k _ ((hx a).trans_lt hk)]; exact J.zero_mem
      | constant c =>
        change homogeneousComponent k (C c)∈J
        rw [homogeneousComponent_eq_zero k _ (by rw [totalDegree_C]; omega)]; exact J.zero_mem
      | add a b =>
        change homogeneousComponent k (values p x a + values p x b)∈J
        rw [map_add]; exact J.add_mem (use a k lo hi) (use b k lo hi)
      | sub a b =>
        change homogeneousComponent k (values p x a - values p x b)∈J
        rw [map_sub]; exact J.sub_mem (use a k lo hi) (use b k lo hi)
      | oneMinus a =>
        change homogeneousComponent k (1-values p x a)∈J
        rw [map_sub,homogeneousComponent_eq_zero k _ (by rw [totalDegree_one]; omega),zero_sub]
        exact J.neg_mem (use a k lo hi)
      | mul a b =>
        change homogeneousComponent k (values p x a * values p x b)∈J
        rw [product_component]
        apply J.sum_mem; intro t ht
        have he := Finset.mem_antidiagonal.mp ht
        by_cases h : d<3*t.1
        · exact J.mul_mem_right _ (use a t.1 h (by omega))
        · exact J.mul_mem_left _ (use b t.2 (by omega) (by omega))

/-- At most `n(d+1)` actual register/degree terms suffice. Each right multiplier
has the complementary degree, and all polynomials are over the original ring. -/
theorem balanced_decomposition (d : ℕ) (hd : 2≤d) {n : ℕ} (p : SLP I R n) (x : I → Poly G R)
    (hx : ∀a,(x a).totalDegree≤1) (out : Fin n) :
    ∃ Q : Fin n × mid d → Poly G R,
      (∀ j,(factor d p x j).IsHomogeneous j.2.val.val ∧ (Q j).IsHomogeneous (d-j.2.val.val)) ∧
      homogeneousComponent d (values p x out)=∑ j,factor d p x j*Q j ∧
      Fintype.card (Fin n × mid d) ≤ n*(d+1) := by
  classical
  have h := component_mem d hd p x hx out d (by omega) le_rfl
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  let Q (j : Fin n × mid d) := homogeneousComponent (d-j.2.val.val) (c j)
  have hf (j : Fin n × mid d) : (factor d p x j).IsHomogeneous j.2.val.val := homogeneousComponent_isHomogeneous _ _
  refine ⟨Q,fun j => ⟨hf j,homogeneousComponent_isHomogeneous _ _⟩,?_,?_⟩
  · have he := congrArg (homogeneousComponent d) hc
    rw [map_sum,homogeneousComponent_of_mem (m:=d) (homogeneousComponent_mem d _),if_pos rfl] at he
    rw [← he]
    exact sum_congr rfl fun j _ => by
      rw [mul_comm (c j),projected_product (by have hj := j.2.val.isLt; omega) _ _ (hf j)]
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (by simpa using Fintype.card_le_of_injective (fun j : mid d => j.val) Subtype.val_injective)

#print axioms product_component
#print axioms projected_product
#print axioms component_mem
#print axioms balanced_decomposition

end Paper7.BalancedFactors
