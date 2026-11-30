import Paper7.AlgebraSmith
import Mathlib.LinearAlgebra.Matrix.Block

/-! Explicitly identify the actually observed coefficient maps. Whole jet
coefficient sum and the top U,V coefficient attain every available scalar
coordinate at every address. -/

namespace Paper7.AlgebraCapacity

open Polynomial
open scoped Polynomial BigOperators

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

structure DualFamilies (Λ : A →ₗ[R] R) (ι : Type*) where
  left : ι → A
  right : ι → A
  diag : ∀ i, Λ (left i * right i) = 1
  off : ∀ i j, i ≠ j → Λ (left i * right j) = 0

theorem readout_width_bound {K : Type*} [Field K] {p n h m : ℕ} (w : CoefficientWord R K p)
    (Λ : A →ₗ[R] R) (u : Module.Basis (Fin m) R A) (good : R → Prop)
    (hnz : ∀ x, good x → x ≠ 0) (H : ReadoutTable Λ good n h) : n ≤ h*m := by
  classical
  obtain ⟨t⟩ := smith_pairing_exists (word_divisibility_total w) m (fun i j => Λ (u i*u j))
  let c := smithReadoutCoordinates Λ u t
  obtain ⟨L,B,ho,hd⟩ := H
  have hb := (observed_nonzero_iff w c n h).mp ⟨L,B,ho,fun i => hnz _ (hd i)⟩
  have hsub : Nat.card {i // c.weight i ≠ 0} ≤ m := by
    simp [Nat.card_eq_fintype_card]
  exact hb.trans (Nat.mul_le_mul_left _ hsub)

theorem full_readout_iff {K : Type*} [Field K] {p m : ℕ} (w : CoefficientWord R K p)
    (Λ : A →ₗ[R] R) (u : Module.Basis (Fin m) R A) (D : DualFamilies Λ (Fin m))
    (good : R → Prop) (h1 : good 1) (hnz : ∀ x, good x → x ≠ 0) (n h : ℕ) :
    ReadoutTable Λ good n h ↔ n ≤ h*m := by
  constructor
  · exact readout_width_bound w Λ u good hnz
  · intro hm
    let e (i : Fin n) : Fin h × Fin m := finProdFinEquiv.symm (Fin.castLE hm i)
    have hin : Function.Injective e := fun _ _ he => Fin.ext
      (congrArg (fun t : Fin (h*m) => t.val) (finProdFinEquiv.symm.injective he))
    obtain ⟨L,B,hval⟩ := gated (fun i => (e i).1) (fun i => D.left (e i).2) (fun i => D.right (e i).2)
    refine ⟨L,B,?_,?_⟩
    · intro i j hij
      rw [hval]
      split_ifs with he
      · exact D.off _ _ (fun he' => hij (hin (Prod.ext he he')))
      · exact map_zero _
    · intro i
      simpa [hval,D.diag] using h1

/-- Clear the upper triangle by an actual inverse matrix over the scalar
ring. The returned right vectors pair to the identity, including at finite
precision and in the presence of zero divisors. -/
noncomputable def dual_of_upper {m : ℕ} (Λ : A →ₗ[R] R) (l r : Fin m → A)
    (hu : ∀ i j, j < i → Λ (l i*r j) = 0) (hd : ∀ i, Λ (l i*r i) = 1) :
    DualFamilies Λ (Fin m) := by
  classical
  let M : Matrix (Fin m) (Fin m) R := fun i j => Λ (l i*r j)
  have ht : M.BlockTriangular id := fun i j hj => hu i j hj
  have hi : IsUnit M.det := by
    rw [Matrix.det_of_upperTriangular ht]
    simp [M,hd]
  let b (j : Fin m) := ∑ k, M⁻¹ k j • r k
  have he (i j : Fin m) : Λ (l i*b j) = (1 : Matrix (Fin m) (Fin m) R) i j := by
    calc
      _ = (M*M⁻¹) i j := by
        simp [b,Finset.mul_sum,map_sum,map_smul,Matrix.mul_apply,M,mul_comm]
      _ = _ := congrFun (congrFun (M.mul_nonsing_inv hi) i) j
  exact ⟨l,b,fun i => by simp [he],fun i j hn => by simp [he,hn]⟩

/-- Extract coefficient k of the unique degree-bounded representative. -/
noncomputable def quotientCoeff {f : R[X]} (hf : f.Monic) (k : ℕ) : AdjoinRoot f →ₗ[R] R :=
  (Polynomial.lcoeff R k).comp (AdjoinRoot.modByMonicHom hf)

theorem quotientCoeff_root_pow [Nontrivial R] {f : R[X]} (hf : f.Monic) {n : ℕ}
    (hn : n < f.natDegree) (k : ℕ) :
    quotientCoeff hf k (AdjoinRoot.root f ^ n) = if k=n then 1 else 0 := by
  change ((AdjoinRoot.modByMonicHom hf) ((AdjoinRoot.mk f X)^n)).coeff k = _
  rw [← map_pow, AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff hf).mpr (Polynomial.degree_lt_degree (by simpa using hn))]
  exact Polynomial.coeff_X_pow n k

/-- The top coefficient pairing of any monic polynomial quotient is
unimodular. High powers may reduce arbitrarily on the unconstrained side
of the triangular pairing. -/
noncomputable def topCoefficientDual [Nontrivial R] {f : R[X]} (hf : f.Monic) :
    DualFamilies (quotientCoeff hf (f.natDegree-1)) (Fin f.natDegree) := by
  apply dual_of_upper _ (fun i => AdjoinRoot.root f ^ (f.natDegree-1-i.val))
    (fun j => AdjoinRoot.root f ^ j.val)
  · intro i j hji
    rw [← pow_add, quotientCoeff_root_pow hf (by have := i.isLt; change j.val < i.val at hji; omega)]
    have hi := i.isLt
    change j.val < i.val at hji
    exact if_neg (by omega)
  · intro i
    have hi := i.isLt
    rw [← pow_add, quotientCoeff_root_pow hf (by omega), if_pos (by omega)]

/-- The actual readout which sums every published V coefficient. -/
noncomputable def coefficientSum (R : Type*) [CommRing R] (ell : ℕ) : Jet R ell →ₗ[R] R :=
  ∑ i : Fin ell, quotientCoeff (monic_X_pow ell) i.val

theorem coefficientSum_root_pow [Nontrivial R] (ell k : ℕ) :
    coefficientSum R ell (jetV R ell ^ k) = if k < ell then 1 else 0 := by
  classical
  by_cases h : k < ell
  · rw [if_pos h, coefficientSum, LinearMap.sum_apply]
    have hk : k < ((X : R[X])^ell).natDegree := by simpa using h
    rw [Finset.sum_eq_single (⟨k,h⟩ : Fin ell)]
    · exact (quotientCoeff_root_pow (monic_X_pow ell) hk k).trans (if_pos rfl)
    · intro j _ hj
      exact (quotientCoeff_root_pow (monic_X_pow ell) hk j.val).trans (if_neg (fun he => hj (Fin.ext he)))
    · simp
  · rw [if_neg h, pow_eq_zero_of_le (Nat.le_of_not_gt h) (jetV_pow R ell), map_zero]

noncomputable def coefficientSumDual [Nontrivial R] (ell : ℕ) :
    DualFamilies (coefficientSum R ell) (Fin ell) := by
  apply dual_of_upper _ (fun i => jetV R ell ^ i.val) (fun j => jetV R ell ^ (ell-1-j.val))
  · intro i j hj
    have hi := i.isLt
    change j.val < i.val at hj
    rw [← pow_add, coefficientSum_root_pow, if_neg (by omega)]
  · intro i
    have hi := i.isLt
    rw [← pow_add, coefficientSum_root_pow, if_pos (by omega)]

noncomputable def jetBasis (R : Type*) [CommRing R] [Nontrivial R] (ell : ℕ) :
    Module.Basis (Fin ell) R (Jet R ell) :=
  (AdjoinRoot.powerBasisAux' (monic_X_pow ell)).reindex (finCongr (natDegree_X_pow ell))

theorem coefficientSum_capacity {K : Type*} [Field K] {p : ℕ} (w : CoefficientWord R K p)
    (ell : ℕ) (good : R → Prop) (h1 : good 1) (hnz : ∀ x, good x → x ≠ 0) (n h : ℕ) :
    ReadoutTable (coefficientSum R ell) good n h ↔ n ≤ h*ell := by
  letI : Nontrivial R := nontrivial_of_ne _ _ w.lastNonzero
  exact full_readout_iff w _ (jetBasis R ell) (coefficientSumDual ell) good h1 hnz n h

section Tower

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
  [IsScalarTower R S T]

noncomputable def towerReadout (lower : S →ₗ[R] R) (upper : T →ₗ[S] S) : T →ₗ[R] R :=
  lower.comp (upper.restrictScalars R)

noncomputable def towerDual {lower : S →ₗ[R] R} {upper : T →ₗ[S] S}
    {ι κ : Type*} (u : DualFamilies lower ι) (v : DualFamilies upper κ) :
    DualFamilies (towerReadout lower upper) (ι × κ) := by
  let l (i : ι × κ) := u.left i.1 • v.left i.2
  let r (i : ι × κ) := u.right i.1 • v.right i.2
  have hp (i j : ι × κ) : towerReadout lower upper (l i*r j) =
      lower ((u.left i.1*u.right j.1) * upper (v.left i.2*v.right j.2)) := by
    simp [towerReadout,l,r,map_smul,smul_eq_mul,mul_assoc,mul_left_comm]
  refine ⟨l,r,?_,?_⟩
  · intro i
    simp [hp, u.diag,v.diag]
  · intro i j hij
    by_cases he : i.2 = j.2
    · have hne : i.1 ≠ j.1 := fun h => hij (Prod.ext h he)
      simp [hp,he,v.diag,u.off _ _ hne]
    · simp [hp,v.off _ _ he]

end Tower

/-- Read the highest U coefficient of the highest V coefficient. -/
noncomputable def mixedTopReadout {f : R[X]} (hf : f.Monic) (ell : ℕ) : Jet (AdjoinRoot f) ell →ₗ[R] R :=
  towerReadout (quotientCoeff hf (f.natDegree-1))
    (quotientCoeff (monic_X_pow ell) (ell-1))

private def dualReindex {Λ : A →ₗ[R] R} {ι κ : Type*} (c : DualFamilies Λ ι) (e : ι ≃ κ) :
    DualFamilies Λ κ :=
  ⟨fun j => c.left (e.symm j), fun j => c.right (e.symm j),
    fun _ => c.diag _, fun _ _ hij => c.off _ _ (fun h => hij (e.symm.injective h))⟩

theorem mixedTop_capacity {K : Type*} [Field K] {p : ℕ} (w : CoefficientWord R K p)
    (f : R[X]) (hf : f.Monic) (hd : 0 < f.natDegree) (ell : ℕ)
    (good : R → Prop) (h1 : good 1) (hnz : ∀ x, good x → x ≠ 0) (n h : ℕ) :
    ReadoutTable (mixedTopReadout hf ell) good n h ↔ n ≤ h*(f.natDegree*ell) := by
  classical
  letI : Nontrivial R := nontrivial_of_ne _ _ w.lastNonzero
  letI : Nontrivial (AdjoinRoot f) := nontrivial_of_ne _ _ (adjoin_of_ne_zero hf hd (one_ne_zero (α := R)))
  let g := (X : (AdjoinRoot f)[X])^ell
  have hg : g.natDegree = ell := natDegree_X_pow _
  let u := (AdjoinRoot.powerBasisAux' hf).smulTower (jetBasis (AdjoinRoot f) ell)
  let b := u.reindex finProdFinEquiv
  let v : DualFamilies (quotientCoeff (monic_X_pow ell) (ell-1)) (Fin ell) := by
    have vv := topCoefficientDual (R := AdjoinRoot f) (monic_X_pow ell)
    simpa only [natDegree_X_pow] using vv
  exact full_readout_iff w _ b (dualReindex (towerDual (topCoefficientDual hf) v) finProdFinEquiv)
    good h1 hnz n h

#print axioms readout_width_bound
#print axioms full_readout_iff
#print axioms dual_of_upper
#print axioms quotientCoeff_root_pow
#print axioms topCoefficientDual
#print axioms coefficientSum_root_pow
#print axioms coefficientSumDual
#print axioms coefficientSum_capacity
#print axioms towerDual
#print axioms mixedTop_capacity

end Paper7.AlgebraCapacity
