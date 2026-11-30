import Paper7.AlgebraSmithMatrices
import Paper7.AlgebraDvrVisibility
import Paper7.AlgebraProjectiveCover

/-! G1. The visible residues of arbitrary test environments and their
exact number on the full module of boundary arrays. This specializes the
rectangular Smith construction to actual DVR power quotients. -/

namespace Paper7.Filtered

open AlgebraCapacity SmallBall
open scoped BigOperators Matrix

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

structure WordSmith (π : O) (p : ℕ) {m n : ℕ} (P : Matrix (Fin m) (Fin n) (DVRWord O p))
    extends RectSmith P where
  exponent : Fin k → ℕ
  unit : Fin k → (DVRWord O p)ˣ
  bounded : ∀ i, exponent i ≤ p
  coefficient : ∀ i, weight i=Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) (π^exponent i)*unit i

noncomputable def computeSmith {π : O} (hπ : Irreducible π) (p : ℕ) {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) (DVRWord O p)) : WordSmith π p P := by
  classical
  let t := Classical.choice (rectangular_smith_exists (dvr_word_comparable (O:=O) p) m n P)
  choose s u hs hu using fun i => word_power_unit hπ p (t.weight i)
  exact ⟨t,s,u,hs,hu⟩

namespace WordSmith

variable {π : O} {p m n l k : ℕ} {P : Matrix (Fin m) (Fin n) (DVRWord O p)}
  {Q : Matrix (Fin l) (Fin k) (DVRWord O p)}

abbrev Remainders (t : WordSmith π p P) (u : WordSmith π p Q) :=
  (i : Fin t.k) → (j : Fin u.k) → DVRWord O (p-(t.exponent i+u.exponent j))

def record (t : WordSmith π p P) (u : WordSmith π p Q)
    (B : Matrix (Fin n) (Fin k) (DVRWord O p)) : t.Remainders u :=
  fun i j => truncate (O:=O) (Nat.sub_le p (t.exponent i+u.exponent j)) ((t.inner*B*u.innerᵀ) i j)

/-- Joint visibility iff, valid also for unequal numbers of tests and boundary directions. -/
theorem visibility (hπ : Irreducible π) (t : WordSmith π p P) (u : WordSmith π p Q)
    (B C : Matrix (Fin n) (Fin k) (DVRWord O p)) :
    P*B*Qᵀ=P*C*Qᵀ ↔ t.record u B=t.record u C := by
  rw [t.see_middle_iff u.toRectSmith]
  have he B (i : Fin t.k) (j : Fin u.k) :
      t.middle u.toRectSmith B i j = t.weight i*((t.inner*B*u.innerᵀ) i j)*u.weight j := by
    simp [RectSmith.middle,Matrix.mul_diagonal,Matrix.diagonal_mul]
  constructor
  · intro h
    funext i j
    have hij := congrFun (congrFun h i) j
    rw [he,he,t.coefficient,u.coefficient] at hij
    exact (doubly_scaled_visibility hπ (t.unit i) (u.unit j) _ _).mp hij
  · intro h
    ext i j
    rw [he,he,t.coefficient,u.coefficient]
    exact (doubly_scaled_visibility hπ (t.unit i) (u.unit j) _ _).mpr (congrFun (congrFun h i) j)

theorem record_onto (t : WordSmith π p P) (u : WordSmith π p Q) :
    Function.Surjective (t.record u) := by
  intro v
  choose z hz using fun i j => Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right
    (Nat.sub_le p (t.exponent i+u.exponent j))) (v i j)
  let M : Matrix (Fin t.k) (Fin u.k) (DVRWord O p) := z
  refine ⟨t.innerInv*M*u.innerInvᵀ,?_⟩
  funext i j
  change truncate _ ((t.inner*(t.innerInv*M*u.innerInvᵀ)*u.innerᵀ) i j) = _
  rw [t.read_all u.toRectSmith]
  exact hz i j

noncomputable def rangeEquivOfKernel {A B C : Type*} (f : A → B) (g : A → C)
    (h : ∀ a b, f a=f b ↔ g a=g b) (hg : Function.Surjective g) : Set.range f ≃ C := by
  classical
  let rep (b : Set.range f) := Classical.choose b.2
  have hr (b : Set.range f) : f (rep b)=b.1 := Classical.choose_spec b.2
  apply Equiv.ofBijective (fun b : Set.range f => g (rep b))
  constructor
  · intro a b hab
    exact Subtype.ext ((hr a).symm.trans (((h _ _).mpr hab).trans (hr b)))
  · intro c
    obtain ⟨a,ha⟩ := hg c
    let b : Set.range f := ⟨f a,a,rfl⟩
    exact ⟨b,((h _ _).mp (hr b)).trans ha⟩

theorem observation_card [Finite (IsLocalRing.ResidueField O)] (hπ : Irreducible π)
    (t : WordSmith π p P) (u : WordSmith π p Q) :
    Nat.card (Set.range (fun B : Matrix (Fin n) (Fin k) (DVRWord O p) => P*B*Qᵀ)) =
      (Nat.card (IsLocalRing.ResidueField O))^(∑ i : Fin t.k, ∑ j : Fin u.k, (p-(t.exponent i+u.exponent j))) := by
  classical
  rw [Nat.card_congr (rangeEquivOfKernel _ _ (visibility hπ t u) (record_onto t u))]
  change Nat.card ((i : Fin t.k) → (j : Fin u.k) → DVRWord O (p-(t.exponent i+u.exponent j))) = _
  simp only [Nat.card_pi,dvr_word_card,Finset.prod_pow_eq_pow_sum]

end WordSmith

#print axioms computeSmith
#print axioms WordSmith.visibility
#print axioms WordSmith.record_onto
#print axioms WordSmith.observation_card

end Paper7.Filtered
