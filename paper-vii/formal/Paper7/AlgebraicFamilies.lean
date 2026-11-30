import Paper7.ArithmeticProjection
import Paper7.PolynomialBounds

/-! Nonuniform algebraic families and polynomial projections. Neither
small descriptions nor an efficient constant generator are built into
nonuniform circuit existence. -/

namespace Paper7.AlgebraicFamilies

open MvPolynomial TreeDescent PolynomialBounds ArithmeticProjection
open scoped BigOperators Classical

structure Family (K : Type) [Field K] where
  Var : ℕ → Type
  finite : ∀ n,Fintype (Var n)
  polynomial : ∀ n,MvPolynomial (Var n) K

attribute [instance] Family.finite

variable {K : Type} [Field K]

def PFamily (f : Family K) : Prop :=
  Bounded (fun n => Fintype.card (f.Var n)) ∧ Bounded (fun n => (f.polynomial n).totalDegree)

def VP (f : Family K) : Prop := PFamily f ∧
  ∃ c : ∀ n,Circuit K (f.Var n) Unit,
    Bounded (fun n => (c n).gates) ∧ ∀ n,(c n).evalMap C X ()=f.polynomial n

structure Witness (f : Family K) where
  Aux : ℕ → Type
  finite : ∀ n,Fintype (Aux n)
  circuit : ∀ n,Circuit K (f.Var n⊕Aux n) Unit

attribute [instance] Witness.finite

def Witness.Valid {f : Family K} (w : Witness f) : Prop :=
  Bounded (fun n => Fintype.card (w.Aux n)) ∧
  Bounded (fun n => (w.circuit n).gates) ∧
  Bounded (fun n => ((w.circuit n).evalMap C X ()).totalDegree) ∧
  ∀ n,(∑ y : w.Aux n → Bool,(w.circuit n).evalMap C
    (Sum.elim X (fun j => C (BooleanSection.bitValue (y j)))) ())=f.polynomial n

def VNP (f : Family K) : Prop := PFamily f ∧ ∃ w : Witness f,w.Valid

structure Projection (f g : Family K) where
  index : ℕ → ℕ
  bounded : Bounded index
  wires : ∀ n,g.Var (index n) → Wire K (f.Var n)
  correct : ∀ n,project (wires n) (g.polynomial (index n))=f.polynomial n

def Projection.refl (f : Family K) : Projection f f :=
  ⟨id,PolynomialBounds.identity,fun _ => Sum.inl,fun _ => ArithmeticProjection.identity _⟩

def Projection.trans {f g h : Family K} (p : Projection f g) (q : Projection g h) : Projection f h where
  index n := q.index (p.index n)
  bounded := PolynomialBounds.comp q.bounded p.bounded
  wires n := compose (p.wires n) (q.wires (p.index n))
  correct n := by rw [← composition,q.correct,p.correct]

theorem projection_VP {f g : Family K} (p : Projection f g) (hf : PFamily f) (hg : VP g) : VP f := by
  obtain ⟨_,c,hc,he⟩ := hg
  refine ⟨hf,fun n => ArithmeticProjection.circuit (p.wires n) (c (p.index n)),?_,?_⟩
  · simpa only [ArithmeticProjection.cost] using PolynomialBounds.comp hc p.bounded
  · intro n
    rw [ArithmeticProjection.correct,he,p.correct]

def Complete (f : Family K) : Prop := VNP f ∧ ∀ g : Family K,VNP g → Nonempty (Projection g f)

def Equality (K : Type) [Field K] : Prop := ∀ f : Family K,VP f ↔ VNP f

theorem complete_projection {h f : Family K} (hh : Complete h) (hf : VNP f)
    (p : Projection h f) : Complete f := by
  refine ⟨hf,?_⟩
  intro g hg
  obtain ⟨q⟩ := hh.2 g hg
  exact ⟨q.trans p⟩

theorem equality_to_member {f : Family K} (h : Equality K) (hf : VNP f) : VP f := (h f).mpr hf

theorem complete_member_to_inclusion {f : Family K} (hc : Complete f) (hf : VP f) :
    ∀ g : Family K,VNP g → VP g := by
  intro g hg
  obtain ⟨p⟩ := hc.2 g hg
  exact projection_VP p hg.1 hf

#print axioms projection_VP
#print axioms complete_projection
#print axioms complete_member_to_inclusion

end Paper7.AlgebraicFamilies
