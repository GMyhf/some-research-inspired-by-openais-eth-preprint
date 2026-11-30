import Paper7.AlgebraPermissionBitPrice

/-! One coordinate of each product in an explicitly based finite algebra
costs the square of the number of basis vectors in the single-digit bound,
with public structure constants at the actual residue width. -/

namespace Paper7.PermissionCoordinates

open Finset PermissionDegree PermissionBitPrice MaskRank WordRestriction
open scoped Classical BigOperators

variable {t e d : ℕ} {S : Type} [CommRing S] [Algebra (Word d) S]
  (basis : Module.Basis (Fin e) (Word d) S)

theorem coordinate (x y : S) (j : Fin e) :
    basis.repr (x * y) j =
      ∑ a, ∑ b, (basis.repr x a * basis.repr y b) * basis.repr (basis a * basis b) j := by
  calc
    _ = basis.repr ((∑ a, basis.repr x a • basis a) * (∑ b, basis.repr y b • basis b)) j := by
      rw [basis.sum_repr, basis.sum_repr]
    _ = _ := by
      simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
        Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      ring

variable (axis : Fin t → Fin e) (weight : Fin t → Word d)

theorem square_terms {X Y : Type} (l : X → Fin t → S) (r : Y → Fin t → S) :
    ∃ a : Matrix X (Fin (t * e^2)) (Word d), ∃ b : Matrix (Fin (t * e^2)) Y (Word d), ∀ x y,
      (a * b) x y = ∑ i, weight i * basis.repr (l x i * r y i) (axis i) := by
  let Z := Fin t × (Fin e × Fin e)
  let ix : Fin (t*e^2) ≃ Z := (Fintype.equivFinOfCardEq (by simp [Z, sq])).symm
  let a (x : X) (z : Z) := weight z.1 * basis.repr (l x z.1) z.2.1 * basis.repr (basis z.2.1 * basis z.2.2) (axis z.1)
  let b (z : Z) (y : Y) := basis.repr (r y z.1) z.2.2
  refine ⟨fun x i => a x (ix i), fun i y => b (ix i) y, ?_⟩
  intro x y
  rw [Matrix.mul_apply, ix.sum_comp (fun z => a x z * b z y), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [coordinate, mul_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  dsimp only [a, b]
  ring

variable {N k K u : ℕ} {A : Type} [Fintype A] [DecidableEq A]
  (s : Source N k K u A) (word : CopyCuts.Port N K → HeavyWords.Word u A)
  (owned : ∀ p, word (pin s p) = s.words p.2) (coord : Fin t → Fin (u+1))
  (family : (i : Fin t) → (a : A) → ({p : CopyCuts.Port N K // word p (coord i) = a} → Bool) → S)

noncomputable def read (x : Input N K) : F₂ :=
  wordBit d (∑ i, weight i * basis.repr (entrances word coord family x i) (axis i))

include owned in
theorem original (root : Fin N) (large : 2 ≤ N) :
    let C := capacity (terms (t * e^2) d) (2^d)
    (Parity s root (read basis axis weight word coord family) → 2^k ≤ C) ∧
    (Promised s root (read basis axis weight word coord family) →
      k.choose (k/2) ≤ C) := by
  obtain ⟨l, r, fact⟩ := realized s word owned coord family
  obtain ⟨a, b, prod⟩ := square_terms basis axis weight l r
  let M : Matrix (Side k) (Side k) F₂ := (a*b).map (wordBit d)
  have eval (x y) : M x y = read basis axis weight word coord family (setting s x y) := by
    change wordBit d ((a*b) x y) = wordBit d _
    rw [prod]; simp only [fact]
  have upper := observed_rank a b
  change M.rank ≤ _ at upper
  have value := models s root large
  constructor
  · intro correct
    have full := SwitchRank.integral_rank (RingHom.id F₂) (RingHom.id F₂) Function.injective_id (by decide)
      (fun _ => true) M (fun x y => (eval x y).trans ((correct x y).trans (congrArg (fun n : ℕ => (n : F₂)) (value x y))))
    change M.rank = 2 ^ Fintype.card (Fin k) at full
    simpa only [full, Fintype.card_fin] using upper
  · intro correct
    have lower := DecisionMinor.rank_lower (RingHom.id F₂) (RingHom.id F₂) Function.injective_id
      (fun _ => true) (k/2) M (by
        intro x y
        have v := value (DecisionMinor.bits x) (DecisionMinor.bits y)
        exact (eval _ _).trans ((correct x y).trans (congrArg (fun n : ℕ => (n : F₂)) v)))
    change (Fintype.card (Fin k)).choose (k/2) ≤ M.rank at lower
    simpa only [Fintype.card_fin] using lower.trans upper

#print axioms coordinate
#print axioms square_terms
#print axioms original

end Paper7.PermissionCoordinates
