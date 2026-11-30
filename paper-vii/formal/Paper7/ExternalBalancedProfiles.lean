import Paper7.ExternalFiniteZariski
import Paper7.ExternalBalancedGateProfile
import Paper7.AlgebraBalancedWires
import Paper7.AlgebraBalancedProgram

/-! The same fixed grade vector controls every balanced cut, including empty
grade groups. Taking a finite union of circuit strata before Zariski closure
retains one whole grade vector after the degeneration. -/

noncomputable section

namespace Paper7.BalancedFactors.Profiles

open MvPolynomial Finset EuclideanCuts
open scoped BigOperators Classical

/-- A polynomial separates a point from a finite union if one polynomial
separates it from every member. The product also works for an empty union. -/
theorem finite_alternative {G K J : Type*} [Field K] [Fintype J] (A : J → Set (G → K))
    (S : Set (G → K)) (T : G → K) (covered : ∀ z ∈ S, ∃ j, z ∈ A j) (border : Border S T) :
    ∃ j, Border (A j) T :=
  finite_polynomial_alternative A S T covered border

variable {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Field K]

def live {d : ℕ} (m : mid d → ℕ) := {U : eligible V d // 0 < m (grade U)}

instance {d : ℕ} (m : mid d → ℕ) : Fintype (live (V := V) m) :=
  inferInstanceAs (Fintype {U : eligible V d // 0 < m (grade U)})

def stratum (p : E → Bool → V) (q : E → ℕ) (m : mid (Fintype.card V) → ℕ) : Set (Tensor q K) :=
  sumClass p q (fun U : live m => color U.val.val) (fun U => m (grade U.val))

namespace Collection

variable {d : ℕ} {G : Type} {m : mid d → ℕ} (C : Collection d G K m)

/-- Apply the exact squarefree product identity and collect only the
products of the eligible subset's own cardinality. -/
theorem coefficient (s : V ↪ G) (block : G → V) (hs : ∀ v, block (s v) = v) :
    coeff (selection s univ) C.polynomial = ∑ U : eligible V d, ∑ i : Fin (m (grade U)),
      coeff (selection s U.val) (C.left (grade U) i) * coeff (selection s U.valᶜ) (C.right (grade U) i) := by
  let term (U : Finset V) (z : (j : mid d) × Fin (m j)) :=
    coeff (selection s U) (C.left z.1 z.2) * coeff (selection s Uᶜ) (C.right z.1 z.2)
  have sparse (U : Finset V) (z : (j : mid d) × Fin (m j)) (h : U.card ≠ z.1.val.val) : term U z = 0 := by
    dsimp only [term]
    rw [slot_zero (C.left_degree ..) h, zero_mul]
  have outside (U : Finset V) (h : U ∉ eligible V d) : ∑ z, term U z = 0 := by
    apply sum_eq_zero
    intro z _
    apply sparse
    intro eq
    exact h (mem_filter.mpr ⟨mem_univ U, eq ▸ z.1.property⟩)
  have inside (U : eligible V d) : ∑ z, term U.val z = ∑ i, term U.val ⟨grade U,i⟩ := by
    rw [Fintype.sum_sigma]
    apply sum_eq_single (grade U)
    · intro j _ ne
      exact sum_eq_zero fun i _ => sparse _ _ fun eq => ne (Subtype.ext (Fin.ext eq.symm))
    · simp
  calc
    _ = ∑ z, ∑ U : Finset V, term U z := by
      rw [polynomial, coeff_sum]
      simp_rw [slot_product s block hs]
      rfl
    _ = ∑ U : Finset V, ∑ z, term U z := sum_comm
    _ = ∑ U ∈ eligible V d, ∑ z, term U z :=
      (sum_subset (subset_univ _) (fun U _ hu => outside U hu)).symm
    _ = ∑ U : eligible V d, ∑ z, term U.val z := (sum_attach _ _).symm
    _ = _ := sum_congr rfl fun U _ => inside U

end Collection

/-- Exact rank `≤ m_|U|` at the original half-edge slots. The sum indexes
only positive groups, so the logarithmic price never takes `log 0`. -/
theorem ranks (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    {m : mid (Fintype.card V) → ℕ} (C : Collection (Fintype.card V) (SlotVar p q) K m) :
    coefficientTensor p q C.polynomial ∈ stratum p q m := by
  let Y (U : eligible V (Fintype.card V)) : Tensor q K := fun x =>
    ∑ i : Fin (m (grade U)), coeff (selection (chosen p q x) U.val) (C.left (grade U) i) *
      coeff (selection (chosen p q x) U.valᶜ) (C.right (grade U) i)
  have empty (U : {U : eligible V (Fintype.card V) // ¬ 0 < m (grade U)}) : Y U.val = 0 := by
    have hz : m (grade U.val) = 0 := Nat.eq_zero_of_not_pos U.property
    let : IsEmpty (Fin (m (grade U.val))) := ⟨fun i => by have h := i.isLt; omega⟩
    funext x
    simp [Y]
  refine ⟨fun U => Y U.val, fun U => term_rank p q hq U.val.val _ _, ?_⟩
  have all : coefficientTensor p q C.polynomial = ∑ U, Y U := by
    funext x
    rw [Finset.sum_apply]
    exact C.coefficient (chosen p q x) Sigma.fst (fun _ => rfl)
  rw [all, ← Fintype.sum_subtype_add_sum_subtype (fun U => 0 < m (grade U)) Y]
  simp only [empty, sum_const_zero, add_zero]
  exact sum_congr (Finset.ext fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩) (fun _ _ => rfl)

#print axioms finite_alternative
#print axioms Collection.coefficient
#print axioms ranks

end Paper7.BalancedFactors.Profiles
