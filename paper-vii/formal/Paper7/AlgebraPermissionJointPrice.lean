import Paper7.AlgebraPermissionJointStates
import Paper7.AlgebraTwoPrices

/-! An arbitrary decoder of finitely many joint field states expanded at its
own original source cut. Different blocks can then pay different cut prices. -/

namespace Paper7.PermissionJointPrice

open Finset MvPolynomial CopyCuts SwitchRank WordRestriction AnalysisSplit
open scoped Classical BigOperators

variable {N K k u : ℕ} {Q A J L R F : Type}
variable [Field L] (C : Q → Port N K → Bool)

abbrev Side (q : Q) (v : Bool) := {p : Port N K // C q p = v} → Bool

structure Block (C : Q → Port N K → Bool) (L : Type) where
  cut : Q
  width : ℕ
  coordinates : ℕ
  constant : Fin coordinates → L
  weight : Fin coordinates → Fin width → L
  left : Side C cut true → Fin width → L
  right : Side C cut false → Fin width → L
  decode : (Fin coordinates → L) → L
  scale : L

variable {C} (b : Block C L)

def inputs (x : Side C b.cut true) (y : Side C b.cut false) (i : Fin b.width) :=
  b.left x i * b.right y i

def value (x : Port N K → Bool) : L :=
  b.scale * b.decode (PermissionJointStates.observe b.constant b.weight
    (inputs b (fun p => x p.val) (fun p => x p.val)))

noncomputable def states := PermissionJointStates.image b.constant b.weight (inputs b)
noncomputable def degree := (states b).card - 1
noncomputable def cap := (b.width + degree b).choose (degree b)
noncomputable def poly := (PermissionJointStates.actual b.constant b.weight (inputs b) b.decode).choose

theorem size : (poly b).support.card ≤ cap b := PermissionDegree.support_size _
  (PermissionJointStates.actual b.constant b.weight (inputs b) b.decode).choose_spec.1

noncomputable def term (d : (poly b).support) : Term C L where
  atCut := b.cut
  scale := b.scale * coeff d.val (poly b)
  yes x := ∏ i, (b.left x i) ^ (d.val i)
  no y := ∏ i, (b.right y i) ^ (d.val i)

theorem expansion (x : Port N K → Bool) :
    (∑ d : (poly b).support, work C (term b d) x) = value b x := by
  let a : Side C b.cut true := fun p => x p.val
  let y : Side C b.cut false := fun p => x p.val
  have h := (PermissionJointStates.actual b.constant b.weight (inputs b) b.decode).choose_spec.2 a y
  change eval (inputs b a y) (poly b) = _ at h
  change _ = b.scale * b.decode (PermissionJointStates.observe b.constant b.weight (inputs b a y))
  rw [← h,eval_eq',mul_sum]
  dsimp only [work,term]
  rw [← sum_coe_sort (poly b).support (fun d => b.scale * (coeff d (poly b) * ∏ i, (inputs b a y i) ^ (d i)))]
  apply sum_congr rfl
  intro d _
  simp [inputs,a,y,mul_pow,Finset.prod_mul_distrib,mul_assoc]

variable [Fintype J] (B : J → Block C L)
abbrev Index := (j : J) × (poly (B j)).support

noncomputable def terms (i : Index B) : Term C L := term (B i.1) i.2

theorem grouped (x : Port N K → Bool) :
    (∑ i : Index B, work C (terms B i) x) = ∑ j, value (B j) x := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl (fun j _ => expansion (B j) x)

theorem price (m : Q → ℕ) :
    (∑ i : Index B, 1/(2:ℚ)^m (terms B i).atCut) ≤
      ∑ j, cap (B j) * (1/(2:ℚ)^m (B j).cut) := by
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro j _
  simp only [terms,term,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  gcongr
  exact_mod_cast size (B j)

variable [DecidableEq A] [Fintype Q] [DecidableEq Q] [Nonempty Q] [CommRing R] [Field F]
  (s : WordRestriction.Source N k K u A) (δ : Fin k → Bool) (m : Q → ℕ) (width : ∀ q, m q ≤ k)
  (good : ∀ q, (m q : ℚ) ≤ |BangCore.dot (vec (SixFactors.owner s C false) (SixFactors.owner s C true) q)
    (BangCore.bitSign ∘ δ)|)
  (root : Fin N) (large : 2 ≤ N) (φ : R →+* L) (ψ : R →+* F) (inj : Function.Injective φ)
  (out : (Port N K → Bool) → R) (row : ∀ x, φ (out x) = ∑ j, value (B j) x)

include width good large inj row in
omit [DecidableEq A] [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem original :
    (((2 : F) = 0) → (∀ x, ψ (out x) = (countCNF root x : F)) →
       1 ≤ ∑ j, cap (B j) * (1/(2:ℚ)^m (B j).cut)) ∧
    ((∀ x, countCNF root x ≤ 1 → ψ (out x) = (countCNF root x : F)) →
       (k.choose (k / 2) : ℚ)/2^k ≤ ∑ j, cap (B j) * (1/(2:ℚ)^m (B j).cut)) := by
  have eqn (x) := (row x).trans (grouped B x).symm
  have w (i : Index B) := width (terms B i).atCut
  constructor
  · intro two correct
    exact (TwoPrices.rank_one k _ w (SixFactors.count s δ m good root large φ ψ inj out
      (terms B) eqn two correct)).trans (price B m)
  · intro correct
    exact (TwoPrices.normalize _ k _ w (SixFactors.decision s δ m good root large φ ψ inj out
      (terms B) eqn correct)).trans (price B m)

#print axioms expansion
#print axioms size
#print axioms original

end Paper7.PermissionJointPrice
