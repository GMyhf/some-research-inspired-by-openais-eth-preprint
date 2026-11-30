import Paper7.RationalCircuit
import Mathlib.Combinatorics.Nullstellensatz

/-! Realized trace selection on determining domains and finite grids.
Numerators/denominators come from the actual costed rational compiler.
Unrealized traces are removed before the zero-set-cover argument. -/

namespace Paper7.TraceTransfer

open RationalCircuit MvPolynomial
open scoped BigOperators

variable {I F T : Type*} [Field F] [Fintype T]

def Determining (D : Set (I → F)) : Prop :=
  ∀ P : MvPolynomial I F, (∀ x ∈ D, eval x P = 0) → P = 0

abbrev Active (D : Set (I → F)) (allowed : T → Set (I → F)) :=
  {t : T // ∃ x ∈ D, x ∈ allowed t}

noncomputable instance activeFintype (D : Set (I → F)) (allowed : T → Set (I → F)) :
    Fintype (Active D allowed) := Fintype.ofFinite _

private theorem cover_product_zero
    (D : Set (I → F)) (allowed : T → Set (I → F)) (traces : T → Trace I F)
    (H : MvPolynomial I F)
    (cover : ∀ x ∈ D, ∃ t, x ∈ allowed t)
    (correct : ∀ t x, x ∈ D → x ∈ allowed t → (traces t).run x = some (eval x H)) :
    ∀ x ∈ D, eval x (∏ t : Active D allowed, ((traces t.val).num-H*(traces t.val).den)) = 0 := by
  classical
  intro x hx
  obtain ⟨t,ht⟩ := cover x hx
  let active : Active D allowed := ⟨t,x,hx,ht⟩
  have he := (traces t).run_polynomials x (eval x H) (correct t x hx ht)
  rw [eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ active)
  simp only [active,eval_sub,eval_mul]
  exact sub_eq_zero.mpr ((div_eq_iff he.1).mp he.2)

private theorem select_factor (D : Set (I → F)) (allowed : T → Set (I → F))
    (traces : T → Trace I F) (H : MvPolynomial I F)
    (correct : ∀ t x, x ∈ D → x ∈ allowed t → (traces t).run x = some (eval x H))
    (hprod : (∏ t : Active D allowed, ((traces t.val).num-H*(traces t.val).den)) = 0) :
    ∃ t : T, (∃ x ∈ D, x ∈ allowed t) ∧ (traces t).den ≠ 0 ∧
      (traces t).num = H*(traces t).den := by
  classical
  obtain ⟨t,_,ht⟩ := Finset.prod_eq_zero_iff.mp hprod
  obtain ⟨x,hx,ha⟩ := t.property
  exact ⟨t.val,⟨x,hx,ha⟩,(traces t.val).den_ne_zero x (eval x H) (correct t.val x hx ha),
    sub_eq_zero.mp ht⟩

/-- A genuinely realized, legal rational program has a formally correct
output. Its numerator and denominator remain the same charged shared DAG. -/
theorem determining_trace (D : Set (I → F)) (hD : Determining D)
    (allowed : T → Set (I → F)) (traces : T → Trace I F) (H : MvPolynomial I F)
    (cover : ∀ x ∈ D, ∃ t, x ∈ allowed t)
    (correct : ∀ t x, x ∈ D → x ∈ allowed t → (traces t).run x = some (eval x H)) :
    ∃ t : T, (∃ x ∈ D, x ∈ allowed t) ∧ (traces t).den ≠ 0 ∧
      (traces t).num = H*(traces t).den ∧
      (compile (traces t).program).length ≤ 4*(traces t).length+1 := by
  obtain ⟨t,ha,hd,he⟩ := select_factor D allowed traces H correct
    (hD _ (cover_product_zero D allowed traces H cover correct))
  exact ⟨t,ha,hd,he,cleared_cost _⟩

/-- The exact coordinate-degree grid criterion. It permits different error
degree caps in the different coordinates and counts only finite traces. -/
theorem grid_trace [Finite I] (S : I → Finset F)
    (allowed : T → Set (I → F)) (traces : T → Trace I F) (H : MvPolynomial I F)
    (bound : I → ℕ)
    (hdegree : ∀ t i, ((traces t).num-H*(traces t).den).degreeOf i ≤ bound i)
    (hsize : ∀ i, Fintype.card T * bound i < (S i).card)
    (cover : ∀ x, (∀ i, x i ∈ S i) → ∃ t, x ∈ allowed t)
    (correct : ∀ t x, (∀ i, x i ∈ S i) → x ∈ allowed t →
      (traces t).run x = some (eval x H)) :
    ∃ t : T, (∃ x, (∀ i, x i ∈ S i) ∧ x ∈ allowed t) ∧
      (traces t).den ≠ 0 ∧ (traces t).num = H*(traces t).den ∧
      (compile (traces t).program).length ≤ 4*(traces t).length+1 := by
  classical
  let D : Set (I → F) := {x | ∀ i, x i ∈ S i}
  let err (t : Active D allowed) := (traces t.val).num-H*(traces t.val).den
  have hcard : Fintype.card (Active D allowed) ≤ Fintype.card T :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hz : (∏ t : Active D allowed, err t) = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ S
    · intro i
      calc
        _ ≤ ∑ t : Active D allowed, (err t).degreeOf i := degreeOf_prod_le i _ _
        _ ≤ ∑ _t : Active D allowed, bound i := Finset.sum_le_sum (fun t _ => hdegree t.val i)
        _ = Fintype.card (Active D allowed)*bound i := by simp
        _ ≤ Fintype.card T*bound i := Nat.mul_le_mul_right _ hcard
        _ < (S i).card := hsize i
    · exact cover_product_zero D allowed traces H cover correct
  obtain ⟨t,ha,hd,he⟩ := select_factor D allowed traces H correct hz
  exact ⟨t,ha,hd,he,cleared_cost _⟩

def pointTrace (c : F) : Trace Unit F where
  length := 3
  program := .push (.push (.push .empty (.input ())) (.constant c)) (.sub 1 0)
  output := 0

theorem pointTrace_run (c : F) (x : Unit → F) : (pointTrace c).run x = some (x ()-c) := by
  simp [pointTrace,Trace.run,evaluate,Gate.value]
  rfl

theorem pointTrace_num (c : F) : (pointTrace c).num = X ()-C c := by
  change (X () * 1 - C c * 1) = X ()-C c
  simp

theorem pointTrace_den (c : F) : (pointTrace c).den = 1 := by
  change (1 : MvPolynomial Unit F)*1 = 1
  simp

/-- At the equality boundary one linear trace for every grid point is a
correct cover, although no trace is a correct formal computation of zero.
This works on every nonempty finite subset of every field. -/
theorem grid_boundary_counterexample (S : Finset F) (hS : S.Nonempty) :
    (∀ x : Unit → F, x () ∈ S →
      ∃ c : S, (pointTrace c.val).run x = some 0) ∧
    (∀ c : S, (pointTrace c.val).den ≠ 0 ∧ (pointTrace c.val).num ≠ 0) ∧
    (∀ c : S, ((pointTrace c.val).num).degreeOf () ≤ 1) ∧
    Fintype.card S*1 = S.card ∧ (∃ x : Unit → F, x () ∈ S) := by
  classical
  refine ⟨?_,?_,?_,by simp,?_⟩
  · intro x hx
    exact ⟨⟨x (),hx⟩,by simp [pointTrace_run]⟩
  · intro c
    refine ⟨by simp [pointTrace_den],?_⟩
    intro hz
    have hh := (pointTrace c.val).run_polynomials (fun _ => c.val+1) 1
      (by simp [pointTrace_run])
    rw [hz] at hh
    simp at hh
  · intro c
    rw [pointTrace_num]
    exact (degreeOf_sub_le _ _ _).trans (by simp [degreeOf_X])
  · obtain ⟨a,ha⟩ := hS
    exact ⟨fun _ => a,ha⟩

#print axioms determining_trace
#print axioms grid_trace
#print axioms pointTrace_run
#print axioms pointTrace_num
#print axioms pointTrace_den
#print axioms grid_boundary_counterexample

end Paper7.TraceTransfer
