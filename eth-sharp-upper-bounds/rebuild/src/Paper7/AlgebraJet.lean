import Paper7.AlgebraGenerators
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! The actual two-step quotient Z/(2^p)[U]/(f)[V]/(V^ell), with
coefficient reduction, residue map, and both ideal generation filtrations. -/

namespace Paper7.AlgebraCapacity

open Polynomial
open scoped Polynomial BigOperators

variable {R S K : Type*} [CommRing R] [CommRing S]

private theorem eval_mapped_root (φ : R →+* S) (f q : R[X]) :
    q.eval₂ ((AdjoinRoot.of (f.map φ)).comp φ) (AdjoinRoot.root (f.map φ)) =
      AdjoinRoot.mk (f.map φ) (q.map φ) := by
  rw [← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def,
    AdjoinRoot.aeval_eq]

/-- Coefficient reduction on a polynomial quotient maps the adjoined root
to the adjoined root, including for non-domain coefficient rings. -/
noncomputable def adjoinMap (φ : R →+* S) (f : R[X]) :
    AdjoinRoot f →+* AdjoinRoot (f.map φ) :=
  AdjoinRoot.lift ((AdjoinRoot.of (f.map φ)).comp φ) (AdjoinRoot.root (f.map φ))
    ((eval_mapped_root φ f f).trans AdjoinRoot.mk_self)

@[simp] theorem adjoinMap_mk (φ : R →+* S) (f q : R[X]) :
    adjoinMap φ f (AdjoinRoot.mk f q) = AdjoinRoot.mk (f.map φ) (q.map φ) :=
  (AdjoinRoot.lift_mk _ _).trans (eval_mapped_root φ f q)

theorem adjoinMap_surjective (φ : R →+* S) (hsur : Function.Surjective φ) (f : R[X]) :
    Function.Surjective (adjoinMap φ f) := by
  intro x
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨t, rfl⟩ := Polynomial.map_surjective φ hsur q
  exact ⟨_, adjoinMap_mk φ f t⟩

theorem adjoinMap_kernel (π : R) (φ : R →+* S) (hsur : Function.Surjective φ)
    (hk : ∀ x, φ x = 0 → π ∣ x) (f : R[X]) (x : AdjoinRoot f)
    (hx : adjoinMap φ f x = 0) : AdjoinRoot.of f π ∣ x := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [adjoinMap_mk, AdjoinRoot.mk_eq_zero] at hx
  obtain ⟨c, hc⟩ := hx
  obtain ⟨b, hb⟩ := Polynomial.map_surjective φ hsur c
  have hm : (q - f * b).map φ = 0 := by simp [Polynomial.map_sub, Polynomial.map_mul, hb, hc]
  have hd : C π ∣ q - f * b := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply hk
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using congrArg (fun u : S[X] => u.coeff i) hm
  obtain ⟨t, ht⟩ := hd
  refine ⟨AdjoinRoot.mk f t, ?_⟩
  have hq := congrArg (AdjoinRoot.mk f) ht
  simpa [map_sub, map_mul] using hq

theorem isUnit_of_nilpotent_kernel (π : R) (φ : R →+* S) (hsur : Function.Surjective φ)
    (hk : ∀ x, φ x = 0 → π ∣ x) (hnil : IsNilpotent π) (x : R) (hu : IsUnit (φ x)) :
    IsUnit x := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨y, hy⟩ := hsur (↑u⁻¹)
  have hxy : φ (x*y-1) = 0 := by simp [map_sub, map_mul, ← hu, hy]
  obtain ⟨z, hz⟩ := hk _ hxy
  have hnil' : IsNilpotent (x*y-1) := by
    obtain ⟨n, hn⟩ := hnil
    exact ⟨n, by rw [hz, mul_pow, hn, zero_mul]⟩
  exact isUnit_of_mul_isUnit_left (by simpa using hnil'.isUnit_add_one : IsUnit (x*y))

theorem power_unit_or_dvd [Field K] (π : R) (φ : R →+* K)
    (hsur : Function.Surjective φ) (hk : ∀ x, φ x = 0 → π ∣ x)
    (n : ℕ) (hnil : π ^ n = 0) (k : ℕ) (x : R) :
    (∃ j < k, ∃ u : Rˣ, x = π ^ j * u) ∨ π ^ k ∣ x := by
  induction k with
  | zero => exact Or.inr (by simp)
  | succ k ih =>
    rcases ih with ⟨j,hj,u,hu⟩ | ⟨y,hy⟩
    · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, u, hu⟩
    · by_cases h0 : φ y = 0
      · obtain ⟨z,hz⟩ := hk y h0
        exact Or.inr ⟨z, by rw [hy, hz, pow_succ, mul_assoc]⟩
      · obtain ⟨u, hu⟩ := isUnit_of_nilpotent_kernel π φ hsur hk ⟨n,hnil⟩ y
          (isUnit_iff_ne_zero.mpr h0)
        exact Or.inl ⟨k, Nat.lt_succ_self _, u, by rw [hu, hy]⟩

theorem principal_of_field_quotient [Field K] (π : R) (φ : R →+* K)
    (hsur : Function.Surjective φ) (hk : ∀ x, φ x = 0 → π ∣ x)
    (n : ℕ) (hnil : π ^ n = 0) : IsPrincipalIdealRing R := by
  classical
  constructor
  intro I
  have hex : ∃ j, π ^ j ∈ I := ⟨n, hnil ▸ I.zero_mem⟩
  let j := Nat.find hex
  have hj : π ^ j ∈ I := Nat.find_spec hex
  refine ⟨π ^ j, le_antisymm ?_ (Submodule.span_le.mpr (by simpa using hj))⟩
  intro x hx
  change x ∈ Ideal.span {π^j}
  apply Ideal.mem_span_singleton.mpr
  rcases power_unit_or_dvd π φ hsur hk n hnil n x with ⟨k,_,u,hxk⟩ | hzero
  · have hkI : π ^ k ∈ I := by
      have hh := I.mul_mem_right (↑(u⁻¹) : R) hx
      simpa [hxk, mul_assoc] using hh
    exact dvd_trans (pow_dvd_pow π (Nat.find_min' hex hkI)) ⟨_,hxk⟩
  · have hx0 : x = 0 := by simpa [hnil] using hzero
    rw [hx0]
    exact dvd_zero _

/-- A truncated V-word, literally the polynomial quotient D[V]/(V^ell). -/
abbrev Jet (D : Type*) [CommRing D] (ell : ℕ) := AdjoinRoot ((X : D[X]) ^ ell)

/-- Image of the polynomial indeterminate V. -/
noncomputable def jetV (D : Type*) [CommRing D] (ell : ℕ) : Jet D ell := AdjoinRoot.root _

theorem jetV_pow (D : Type*) [CommRing D] (ell : ℕ) : jetV D ell ^ ell = 0 := by
  change (AdjoinRoot.mk ((X : D[X]) ^ ell) X) ^ ell = 0
  rw [← map_pow, AdjoinRoot.mk_self]

noncomputable def jetConstant {ell : ℕ} (hl : 0 < ell) : Jet R ell →+* R :=
  AdjoinRoot.lift (RingHom.id R) 0 (by simp [Nat.ne_of_gt hl])

theorem jetConstant_surjective {ell : ℕ} (hl : 0 < ell) :
    Function.Surjective (jetConstant (R := R) hl) := by
  intro x
  exact ⟨AdjoinRoot.of _ x, AdjoinRoot.lift_of _⟩

theorem jetConstant_kernel {ell : ℕ} (hl : 0 < ell) (x : Jet R ell)
    (hx : jetConstant hl x = 0) : jetV R ell ∣ x := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  have hq : q.coeff 0 = 0 := by simpa [jetConstant, ← Polynomial.coeff_zero_eq_eval_zero] using hx
  obtain ⟨b, hb⟩ := Polynomial.X_dvd_iff.mpr hq
  exact ⟨AdjoinRoot.mk _ b, by rw [hb, map_mul]; rfl⟩

/-- Both generator bounds hold for the actual polynomial quotient, requiring
only the coefficient ring's ordinary nilpotent uniformizer and field reduction. -/
theorem jet_ideal_generators [Field K] (π : R) (φ : R →+* K)
    (hsur : Function.Surjective φ) (hk : ∀ x, φ x = 0 → π ∣ x)
    {p ell : ℕ} (hπ : π ^ p = 0) (hl : 0 < ell) (I : Ideal (Jet R ell)) :
    GeneratedByIndex I (Fin (min p ell)) := by
  by_cases h : p ≤ ell
  · rw [min_eq_left h]
    let f := (X : R[X]) ^ ell
    letI : IsPrincipalIdealRing (AdjoinRoot (f.map φ)) :=
      IsPrincipalIdealRing.of_surjective (AdjoinRoot.mk _) AdjoinRoot.mk_surjective
    exact ideal_generators_of_nilpotent (AdjoinRoot.of f π) (adjoinMap φ f)
      (adjoinMap_surjective _ hsur _) (adjoinMap_kernel _ _ hsur hk _) p
      (by rw [← map_pow, hπ, map_zero]) I
  · rw [min_eq_right (Nat.le_of_not_ge h)]
    letI := principal_of_field_quotient π φ hsur hk p hπ
    exact ideal_generators_of_nilpotent (jetV R ell) (jetConstant hl)
      (jetConstant_surjective hl) (jetConstant_kernel hl) ell (jetV_pow R ell) I

#print axioms adjoinMap_mk
#print axioms adjoinMap_surjective
#print axioms adjoinMap_kernel
#print axioms isUnit_of_nilpotent_kernel
#print axioms power_unit_or_dvd
#print axioms principal_of_field_quotient
#print axioms jetV_pow
#print axioms jetConstant_surjective
#print axioms jetConstant_kernel
#print axioms jet_ideal_generators

end Paper7.AlgebraCapacity
