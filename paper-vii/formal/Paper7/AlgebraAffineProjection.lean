import Paper7.AlgebraCoefficientProjection
import Paper7.AlgebraGraphProjection

namespace Paper7.BalancedFactors

open Finset MvPolynomial EuclideanCuts
open scoped BigOperators

variable {G H K : Type} [Field K]

/-- Affine substitution can lower degree, but never increases the degree of
any monomial. In particular every component of a free affine leaf stays free. -/
theorem affine_monomial (s : G → Poly H K) (hs : ∀g,(s g).totalDegree≤1)
    (m : G →₀ ℕ) (a : K) : (eval₂Hom C s (monomial m a)).totalDegree≤m.sum (fun _ e => e) := by
  classical
  rw [coe_eval₂Hom,eval₂_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  change (∏v∈m.support,(s v)^(m v)).totalDegree≤∑v∈m.support,m v
  apply (totalDegree_finset_prod _ _).trans
  apply sum_le_sum
  intro v _
  exact (totalDegree_pow _ _).trans (by simpa [mul_comm] using Nat.mul_le_mul_left (m v) (hs v))

theorem affine_component (s : G → Poly H K) (hs : ∀g,(s g).totalDegree≤1)
    (P : Poly G K) (k : ℕ) : (eval₂Hom C s (homogeneousComponent k P)).totalDegree≤P.totalDegree := by
  classical
  rw [homogeneousComponent_apply,map_sum]
  exact totalDegree_finsetSum_le fun m hm => (affine_monomial s hs _ _).trans (le_totalDegree (mem_filter.mp hm).1)

theorem Subgraph.image_affine {V E W F : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] {p : E → Bool → V} {P : F → Bool → W}
    (h : Subgraph p P) {q : ℕ} (base : Fin q) (v : SlotVar P (fun _ => q)) :
    (h.imageVariable (K:=K) base v).totalDegree≤1 := by
  classical
  unfold Subgraph.imageVariable
  split_ifs <;> simp

#print axioms affine_monomial
#print axioms affine_component
#print axioms Subgraph.image_affine

end Paper7.BalancedFactors
