import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Divisibility.Basic

/-! Kernels for nonunit precision, adaptive finite covers, and tree state lattices.
The finite-cover lemma accepts the numerical fiber bound as a hypothesis.
The bilinear statements work for modules over a valuation ring inside its field.
They leave finite-DVR diagonalization and construction-cost bounds to the paper. -/

namespace NonunitBudget

open scoped BigOperators

/-- Dividing two exact multiples by a nonzero scalar loses exactly the indicated
number of uniformizer powers in their congruence. -/
theorem cancel_public_power {R : Type*} [CommRing R] [IsDomain R]
    {π : R} (hπ : π ≠ 0) (r p : ℕ) (x y : R) :
    π ^ (r + p) ∣ π ^ r * x - π ^ r * y ↔ π ^ p ∣ x - y := by
  rw [pow_add, ← mul_sub]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero _ hπ)
    simpa only [mul_assoc] using ha
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha, mul_assoc]⟩

/-- With a finite input grid covered by the realized traces, a uniform
cardinality cap for the bad traces forces a good realized trace. -/
theorem one_good_trace {ι X : Type*} [DecidableEq X]
    (traces : Finset ι) (grid : Finset X) (domain : ι → Finset X)
    (good : ι → Prop) (bound : ℕ)
    (covered : grid ⊆ traces.biUnion domain)
    (hbad : ∀ i ∈ traces, ¬good i → (domain i).card ≤ bound)
    (sparse : traces.card * bound < grid.card) : ∃ i ∈ traces, good i := by
  classical
  by_contra! hnone
  have hcard : grid.card ≤ traces.card * bound := calc
    grid.card ≤ (traces.biUnion domain).card := Finset.card_le_card covered
    _ ≤ ∑ i ∈ traces, (domain i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ traces, bound := Finset.sum_le_sum (fun i hi => hbad i hi (hnone i hi))
    _ = traces.card * bound := by simp
  exact (Nat.not_lt_of_ge hcard) sparse

section GeneratorReplacement

variable {R A B C : Type*} [CommSemiring R]
variable [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
variable [Module R A] [Module R B] [Module R C]

/-- Arbitrary replacement generators with the same child spans give exactly
the same parent reachable module, even in different child ambient modules. -/
theorem change_child_generators (f : A →ₗ[R] B →ₗ[R] C)
    {sa ta : Set A} {sb tb : Set B}
    (ha : Submodule.span R sa = Submodule.span R ta)
    (hb : Submodule.span R sb = Submodule.span R tb) :
    Submodule.span R (Set.image2 (fun a b => f a b) sa sb) =
      Submodule.span R (Set.image2 (fun a b => f a b) ta tb) := by
  rw [← Submodule.map₂_span_span, ← Submodule.map₂_span_span, ha, hb]

end GeneratorReplacement

/-- Binary tree of state vectors and bilinear joins. Different widths can be
embedded into a common ambient module; the local lemma above permits the
three modules to be unrelated. -/
inductive StateTree (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  | leaf (values : Set M)
  | join (step : M →ₗ[R] M →ₗ[R] M) (left right : StateTree R M)

namespace StateTree

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

def states : StateTree R M → Set M
  | .leaf s => s
  | .join f a b => Set.image2 (fun x y => f x y) a.states b.states

noncomputable def reachable : StateTree R M → Submodule R M
  | .leaf s => Submodule.span R s
  | .join f a b => Submodule.map₂ f a.reachable b.reachable

/-- Computing recursively only with the child modules yields the span of all
complete one-hot state assignments at every subtree. -/
theorem reachable_eq_span (t : StateTree R M) :
    t.reachable = Submodule.span R t.states := by
  induction t with
  | leaf _ => rfl
  | join f a b ha hb =>
    simpa only [reachable, states, ha, hb] using Submodule.map₂_span_span R f a.states b.states

/-- Integrality of the full one-hot coefficients puts the root module in the
integral output lattice, irrespective of the intermediate original coordinates. -/
theorem reachable_le_iff (t : StateTree R M) (integral : Submodule R M) :
    t.reachable ≤ integral ↔ t.states ⊆ (integral : Set M) := by
  rw [reachable_eq_span, Submodule.span_le]

end StateTree

end NonunitBudget

#print axioms NonunitBudget.cancel_public_power
#print axioms NonunitBudget.one_good_trace
#print axioms NonunitBudget.change_child_generators
#print axioms NonunitBudget.StateTree.reachable_eq_span
#print axioms NonunitBudget.StateTree.reachable_le_iff
