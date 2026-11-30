import Paper7.ColorPrefix

/-! Actual independent incidence polynomials for the direct colored
factor translation, including empty scopes and zero coefficient rings. -/

namespace Paper7.ColorFactorDegree

open MvPolynomial
open scoped BigOperators Classical

variable {R : Type*} [CommRing R] {d b q : ℕ}

noncomputable def polynomial (code : Fin q → Fin b → Bool)
    (a : (Fin d → Fin q) → R) : MvPolynomial (Fin d × Fin b) R :=
  ∑ σ, C (a σ)*∏ i : Fin d, ∏ j : Fin b,
    if code (σ i) j then X (i,j) else 1-X (i,j)

theorem literal_degree {I : Type*} (i : I) (z : Bool) :
    (if z then (X i : MvPolynomial I R) else 1-X i).totalDegree≤1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · letI := h
    rw [Subsingleton.elim (if z then (X i : MvPolynomial I R) else 1-X i) 0]
    simp
  letI := h
  cases z
  · exact (totalDegree_sub _ _).trans (by simp)
  · simp

theorem degree (code : Fin q → Fin b → Bool) (a : (Fin d → Fin q) → R) :
    (polynomial code a).totalDegree≤d*b := by
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod _ _).trans
  calc
    _≤∑ _i : Fin d, b := by
      apply Finset.sum_le_sum
      intro i _
      apply (totalDegree_finset_prod _ _).trans
      calc
        _≤∑ _j : Fin b, 1 := Finset.sum_le_sum (fun j _ => literal_degree (i,j) (code (σ i) j))
        _=b := by simp
    _=d*b := by simp

theorem evaluation (code : Fin q → Fin b → Bool) (a : (Fin d → Fin q) → R)
    (y : Fin d × Fin b → R) : eval y (polynomial code a)=
      ∑ σ, a σ*∏ i : Fin d, ∏ j : Fin b, if code (σ i) j then y (i,j) else 1-y (i,j) := by
  simp [polynomial,apply_ite]

variable {V : Type} [Fintype V] (d : V → ℕ)

abbrev Site := Σ v : V, Fin (d v) × Fin b

noncomputable def network (code : Fin q → Fin b → Bool) (a : ∀ v, (Fin (d v) → Fin q) → R) :
    MvPolynomial (Site (b:=b) d) R :=
  ∏ v, rename (fun ij => Sigma.mk v ij) (polynomial code (a v))

theorem network_degree (code : Fin q → Fin b → Bool) (a : ∀ v, (Fin (d v) → Fin q) → R) :
    (network d code a).totalDegree≤(∑ v, d v)*b := by
  apply (totalDegree_finset_prod _ _).trans
  calc
    _≤∑ v, d v*b := Finset.sum_le_sum (fun v _ =>
      (totalDegree_rename_le _ _).trans (degree code (a v)))
    _=_ := (Finset.sum_mul ..).symm

theorem site_count : Fintype.card (Site (b:=b) d)=(∑ v, d v)*b := by
  simp [Fintype.card_sigma,Fintype.card_prod,Finset.sum_mul]

theorem edge_degree (code : Fin q → Fin b → Bool) (a : ∀ v, (Fin (d v) → Fin q) → R)
    (m : ℕ) (ends : ∑ v, d v=2*m) : (network d code a).totalDegree≤2*b*m := by
  have h := network_degree d code a
  rw [ends] at h
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

#print axioms degree
#print axioms evaluation
#print axioms network_degree
#print axioms site_count
#print axioms edge_degree

end Paper7.ColorFactorDegree
