import Paper7.EuclideanGlobalHilbert
import Paper7.ExternalTwoSiteArrays
import Paper7.FinitePrecisionBitPriceOriginal

/-! Both indices of the actual rectangular matrix are placed in the same
ambient Hilbert price system that prices the finite signal network. Left and
right multiplication give its two local tensor maps. -/

noncomputable section

namespace Paper7.CitedEuclidean.TwoSites

open SignalPrice MaskRank
open scoped BigOperators Classical Matrix

variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
variable {K : Type*} [Field K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def axes (I J : Type) [Fintype I] [Fintype J] : Format Bool :=
  Bool.rec (⟨I,inferInstance⟩ : Axis) (⟨J,inferInstance⟩ : Axis)

def asTensor (M : Matrix I J K) : Coeff K (axes I J) := fun z => M (z false) (z true)

def localMatrices (a : Matrix U I K) (b : Matrix J V K) :
    (s : Bool) → (axes I J s).ix → (axes U V s).ix → K :=
  Bool.rec (fun i u => a u i) (fun j v => b j v)

theorem multiply (M : Matrix I J K) (a : Matrix U I K) (b : Matrix J V K) :
    localImage (localMatrices a b) (asTensor M) = asTensor (a * M * b) := by
  funext z
  calc
    _ = ∑ ij : I × J, M ij.1 ij.2 * (b ij.2 (z true) * a (z false) ij.1) := by
      unfold localImage
      apply Fintype.sum_equiv (ExternalPrice.TwoSite.labels (axes I J))
      intro w
      rw [Fintype.prod_bool]
      rfl
    _ = _ := by
      change _ = (a * M * b) (z false) (z true)
      rw [Fintype.sum_prod_type,Matrix.mul_apply]
      simp_rw [Matrix.mul_apply,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem height_multiply (P : Placed K H) (x : Bool → H)
    (M : Matrix I J K) (a : Matrix U I K) (b : Matrix J V K) :
    height P x _ (asTensor (a * M * b)) ≤ height P x _ (asTensor M) := by
  unfold height
  by_cases output : asTensor (a * M * b) = 0
  · rw [if_pos output]
    exact bot_le
  · have input : asTensor M ≠ 0 := by
      intro zero
      apply output
      rw [← multiply, zero]
      funext z
      simp [localImage]
    rw [if_neg output, if_neg input, WithBot.coe_le_coe, ← multiply]
    exact P.monotone x _ _

def sameAxis (n : ℕ) (b : Bool) : (axes (Fin n) (Fin n) b).ix ≃ (finAxis n).ix :=
  Bool.rec (Equiv.refl _) (Equiv.refl _) b

theorem identity_wire (n : ℕ) :
    reindex (sameAxis n) (asTensor (1 : Matrix (Fin n) (Fin n) K)) = wire n := by
  funext z
  change (1 : Matrix (Fin n) (Fin n) K) (z false) (z true) = _
  rw [Matrix.one_apply (n := Fin n) (i := (z false : Fin n)) (j := (z true : Fin n))]
  unfold wire
  by_cases equal : z false = z true
  · simp only [if_pos equal]
  · simp only [if_neg equal]

theorem height_copy (P : Placed K H) (x : Bool → H) (n : ℕ) (hn : 0 < n) :
    height P x _ (asTensor (1 : Matrix (Fin n) (Fin n) K)) =
      ((dist (x false) (x true) * Real.logb 2 n : ℝ) : WithBot ℝ) := by
  have nonzero : asTensor (1 : Matrix (Fin n) (Fin n) K) ≠ 0 := by
    intro zero
    let i : Fin n := ⟨0,hn⟩
    have h := congrFun zero ((ExternalPrice.TwoSite.labels (axes (Fin n) (Fin n))).symm (i,i))
    change (1 : Matrix (Fin n) (Fin n) K) i i = 0 at h
    simp at h
  rw [height, if_neg nonzero, ← reindex_price P x (sameAxis n), identity_wire, P.pairWire]
  rfl

/-- The image coordinates give a local restriction onto the rank wire over
the original coefficient field, including fields in higher universes. -/
private theorem identity_from_matrix (M : Matrix I J K) :
    ∃ (U : Matrix (Fin M.rank) I K) (V : Matrix J (Fin M.rank) K), U * M * V = 1 := by
  classical
  let f := Matrix.toLin' M
  let C := LinearMap.range f
  have dim : Module.finrank K C = M.rank := by rw [Matrix.rank]; rfl
  let e := (Module.finBasisOfFinrankEq K C dim).equivFun
  obtain ⟨l,hl⟩ := C.subtype.exists_leftInverse_of_injective C.ker_subtype
  obtain ⟨r,hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨LinearMap.toMatrix' (e.toLinearMap.comp l), LinearMap.toMatrix' (r.comp e.symm.toLinearMap),?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  apply LinearMap.ext
  intro z
  change e (l (f (r (e.symm z)))) = z
  have right : f (r (e.symm z)) = C.subtype (e.symm z) :=
    congrArg Subtype.val (LinearMap.congr_fun hr (e.symm z))
  have left := LinearMap.congr_fun hl (e.symm z)
  change l (C.subtype (e.symm z)) = e.symm z at left
  rw [right,left,e.apply_symm_apply]

theorem matrix_height (P : Placed K H) (x : Bool → H) (M : Matrix I J K) :
    height P x _ (asTensor M) = if M.rank = 0 then ⊥ else
      ((dist (x false) (x true) * Real.logb 2 M.rank : ℝ) : WithBot ℝ) := by
  by_cases zero : M.rank = 0
  · rw [if_pos zero]
    obtain ⟨a,b,eq⟩ := EuclideanCuts.rank_factors M 0 zero.le
    have vanished : M = 0 := by
      ext i j
      rw [← eq,Matrix.mul_apply]
      simp
    rw [vanished]
    exact if_pos (show asTensor (0 : Matrix I J K) = 0 from rfl)
  · rw [if_neg zero]
    obtain ⟨a,b,eq⟩ := EuclideanCuts.rank_factors M M.rank le_rfl
    obtain ⟨u,v,back⟩ := identity_from_matrix M
    have upper := height_multiply P x (1 : Matrix (Fin M.rank) (Fin M.rank) K) a b
    have lower := height_multiply P x M u v
    rw [Matrix.mul_one,eq,height_copy P x M.rank (Nat.pos_of_ne_zero zero)] at upper
    rw [back,height_copy P x M.rank (Nat.pos_of_ne_zero zero)] at lower
    exact le_antisymm upper lower

def fromPlaced {K : Type} [Field K] (P : Placed K H) (x : Bool → H) :
    TwoSitePrice.Laws K (dist (x false) (x true)) where
  value M := height P x _ (asTensor M)
  restrict M a b := height_multiply P x M a b
  copy := height_copy P x
  zero := by
    intro I J _ _
    exact if_pos (show asTensor (0 : Matrix I J K) = 0 from rfl)

theorem matrix_price {K : Type} [Field K] (P : Placed K H) (x : Bool → H) (M : Matrix I J K) :
    height P x _ (asTensor M) = TwoSitePrice.price (dist (x false) (x true)) M :=
  TwoSitePrice.unique _ (fromPlaced P x) M

open TwoSitePrice
variable {r p j : ℕ} (s : Fin r → ℕ) (hj : j < p)
variable (A : Matrix I (Fin r) (ZMod (2^p))) (B : Matrix (Fin r) J (ZMod (2^p)))

include hj in
theorem observed_bound (P : Placed F₂ H) (x : Bool → H) (nz : observed (j := j) s A B ≠ 0) :
    height P x _ (asTensor (observed (j := j) s A B)) ≤
      ((dist (x false) (x true) * Real.logb 2 (gamma (P := p) (j := j) s) : ℝ) : WithBot ℝ) :=
  extremal s hj A B (fromPlaced P x) dist_nonneg nz

include hj in
theorem universal_attains (P : Placed F₂ H) (x : Bool → H) (positive : 0 < gamma (P := p) (j := j) s) :
    height P x _ (asTensor (witness (P := p) (j := j) s)) =
      ((dist (x false) (x true) * Real.logb 2 (gamma (P := p) (j := j) s) : ℝ) : WithBot ℝ) ∧
    (∀ t, 0 < t → ∀ ht : t ≤ p, IsLeast {k | Filtered.Factors
      ((GeometricBudget.universal (fun i => (2 : ZMod (2^p)) ^ s i)).map
        (ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2^t)))) k} (Nat.card {i // s i < t})) :=
  ⟨attained s hj (fromPlaced P x) positive,fun t ht hp => universal_profile s t ht hp⟩

include hj in
theorem observed_vanishes (P : Placed F₂ H) (x : Bool → H) (empty : gamma (P := p) (j := j) s = 0) :
    observed (j := j) s A B = 0 ∧ height P x _ (asTensor (observed (j := j) s A B)) = ⊥ :=
  vanishes s hj A B (fromPlaced P x) empty

#print axioms multiply
#print axioms height_multiply
#print axioms fromPlaced
#print axioms matrix_height
#print axioms matrix_price
#print axioms observed_bound
#print axioms universal_attains
#print axioms observed_vanishes

end Paper7.CitedEuclidean.TwoSites
