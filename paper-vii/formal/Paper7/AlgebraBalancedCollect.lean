import Paper7.AlgebraBalancedSlots

/-! Collect all gates of a given degree on a particular vertex cut. -/

namespace Paper7.BalancedFactors

open Finset MvPolynomial
open scoped BigOperators

variable {V G K : Type} [Fintype V] [DecidableEq V] [CommRing K]

def eligible (V : Type) [Fintype V] [DecidableEq V] (d : ℕ) : Finset (Finset V) :=
  Finset.univ.filter (fun U => d<3*U.card ∧ 3*U.card≤2*d)

def grade {d : ℕ} (U : eligible V d) : mid d := by
  have h := (Finset.mem_filter.mp U.2).2
  exact ⟨⟨U.1.card,by omega⟩,h⟩

/-- After collecting across equal cuts the sum at each eligible subset has
only `n` rank-one terms, one per original register, regardless of fanout. -/
theorem collect {n d : ℕ} (s : V ↪ G) (block : G → V) (hs : ∀v,block (s v)=v)
    (P Q : Fin n × mid d → Poly G K) (hP : ∀ j,(P j).IsHomogeneous j.2.val.val) :
    coeff (selection s Finset.univ) (∑ j,P j*Q j)= ∑ U : eligible V d, ∑ i : Fin n,
      coeff (selection s U.1) (P (i,grade U))*coeff (selection s U.1ᶜ) (Q (i,grade U)) := by
  classical
  let term (U : Finset V) (j : Fin n × mid d) :=
    coeff (selection s U) (P j)*coeff (selection s Uᶜ) (Q j)
  have sparse (U : Finset V) (j : Fin n × mid d) (h : U.card≠j.2.val.val) : term U j=0 := by
    dsimp only [term]; rw [slot_zero (hP j) h,zero_mul]
  have outside (U : Finset V) (h : U∉eligible V d) : ∑ j,term U j=0 := by
    apply sum_eq_zero; intro j _; apply sparse
    intro hh; apply h
    exact mem_filter.mpr ⟨mem_univ _,hh ▸ j.2.2⟩
  have inside (U : eligible V d) : ∑ j,term U.val j = ∑ i : Fin n,term U.val (i,grade U) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl; intro i _
    apply Finset.sum_eq_single (grade U)
    · intro k _ hk
      apply sparse
      intro hh
      apply hk
      exact Subtype.ext (Fin.ext hh.symm)
    · simp
  calc
    _ = ∑ j, ∑ U : Finset V, term U j := by
      rw [MvPolynomial.coeff_sum]; simp_rw [slot_product s block hs]; rfl
    _ = ∑ U : Finset V, ∑ j,term U j := sum_comm
    _ = ∑ U ∈ eligible V d, ∑ j,term U j :=
      (sum_subset (subset_univ _) (fun U _ hu => outside U hu)).symm
    _ = ∑ U : eligible V d, ∑ j,term U.val j := by
      exact (Finset.sum_attach (eligible V d) (fun U => ∑ j,term U j)).symm
    _ = _ := sum_congr rfl (fun U _ => inside U)

#print axioms collect

end Paper7.BalancedFactors
