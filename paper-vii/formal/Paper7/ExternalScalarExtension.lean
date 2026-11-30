import Paper7.AlgebraBalancedWires
import Paper7.ExternalBinaryTransport
import Paper7.ExternalCoefficientField

/-! Extending the coefficient field preserves the true degree-component
border of the original binary circuits, with identical register references,
free affine leaves and output. In particular the price argument can work
over an algebraic closure of the starting field. -/

noncomputable section

namespace Paper7.BalancedFactors.ScalarExtension

open Finset MvPolynomial EuclideanCuts SharedCircuit
open scoped BigOperators Classical

section Programs

variable {K L G : Type} [Field K] [Field L] [Algebra K L]

def leaf (a : AffineLeaf G K) : AffineLeaf G L :=
  ⟨MvPolynomial.map (algebraMap K L) a.val,(show (MvPolynomial.map (algebraMap K L) a.val).totalDegree ≤ a.val.totalDegree from
    Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans a.property⟩

abbrev ref {n : ℕ} (a : Ref (AffineLeaf G K) n) : Ref (AffineLeaf G L) n :=
  LeafTransport.ref (leaf (L := L)) a

abbrev program {n : ℕ} (p : Program (Node (AffineLeaf G K)) n) : Program (Node (AffineLeaf G L)) n :=
  LeafTransport.program (leaf (L := L)) p

theorem ref_eval {n : ℕ} (a : Ref (AffineLeaf G K) n) (u : Fin n → Poly G K) :
    (ref (L := L) a).value Subtype.val (MvPolynomial.map (algebraMap K L) ∘ u) =
      MvPolynomial.map (algebraMap K L) (a.value Subtype.val u) :=
  LeafTransport.ref_eval (MvPolynomial.map (algebraMap K L)) (leaf (G := G) (K := K) (L := L))
    Subtype.val Subtype.val (fun _ => rfl) a u

theorem program_eval {n : ℕ} (p : Program (Node (AffineLeaf G K)) n) :
    (program (L := L) p).run (Node.value Subtype.val) = MvPolynomial.map (algebraMap K L) ∘ p.run (Node.value Subtype.val) :=
  LeafTransport.program_eval (MvPolynomial.map (algebraMap K L)) (leaf (G := G) (K := K) (L := L))
    Subtype.val Subtype.val (fun _ => rfl) p

theorem exact_circuit (d s : ℕ) {T : Exponents G d → K} (h : T ∈ binaryOutputs G K d s) :
    algebraMap K L ∘ T ∈ binaryOutputs G L d s := by
  obtain ⟨n,hn,p,o,rfl⟩ := h
  refine ⟨n,hn,program p,ref o,?_⟩
  funext m
  rw [program_eval,ref_eval]
  exact (coeff_map (algebraMap K L) _ m.val).symm

theorem border_circuit (d s : ℕ) {T : Exponents G d → K} (h : Border (binaryOutputs G K d s) T) :
    Border (binaryOutputs G L d s) (algebraMap K L ∘ T) := by
  intro f vanishes
  apply border (L := L) (binaryOutputs G K d s) T h f
  rintro z ⟨u,hu,rfl⟩
  exact vanishes _ (exact_circuit d s hu)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

omit [DecidableEq V] in
theorem graph (p : E → Bool → V) (q : E → ℕ) :
    MvPolynomial.map (algebraMap K L) (graphPolynomial p q : Poly _ K) = graphPolynomial p q := by
  simp [graphPolynomial]

omit [DecidableEq V] in
theorem graph_border_field (p : E → Bool → V) (q : E → ℕ) (s : ℕ)
    (h : Border (binaryOutputs (SlotVar p q) K (Fintype.card V) s)
      (coefficients (Fintype.card V) (graphPolynomial p q))) :
    Border (binaryOutputs (SlotVar p q) L (Fintype.card V) s)
      (coefficients (Fintype.card V) (graphPolynomial p q)) := by
  have same : algebraMap K L ∘ coefficients (Fintype.card V) (graphPolynomial p q) =
      coefficients (Fintype.card V) (graphPolynomial p q : Poly _ L) := by
    rw [← graph (K := K) (L := L) p q]
    funext z
    exact (coeff_map (algebraMap K L) _ z.val).symm
  rw [← same]
  exact border_circuit _ s h

end Programs

#print axioms coordinate_eval
#print axioms border
#print axioms program_eval
#print axioms exact_circuit
#print axioms border_circuit
#print axioms graph_border_field

end Paper7.BalancedFactors.ScalarExtension
