import Paper7.BlockCover

/-! Numerical pin rays identify the lowest fully covered component.  The
number of nonzero scales is reduced by the forced order of vanishing. -/

namespace Paper7.BlockCover

open scoped BigOperators
open MvPolynomial SharedCircuit

variable {B : Type} {R : Type*} [Fintype B] [CommRing R]

noncomputable def ray (z : B → Bool) : MvPolynomial (Vars B) R →+* Polynomial R :=
  (Polynomial.mapRingHom (eval (pin z))).comp DegreeComponent.scale

omit [Fintype B] in
theorem ray_coefficient (z : B → Bool) (P : MvPolynomial (Vars B) R) (k : ℕ) :
    (ray z P).coeff k = eval (pin z) (homogeneousComponent k P) := by
  change ((DegreeComponent.scale P).map (eval (pin z))).coeff k = _
  rw [Polynomial.coeff_map,DegreeComponent.scale_coefficient]

omit [Fintype B] in
@[simp] theorem ray_X (z : B → Bool) (ib : Vars B) :
    ray (R := R) z (X ib) = Polynomial.C (pin z ib)*Polynomial.X := by
  simp [ray,DegreeComponent.scale]

omit [Fintype B] in
@[simp] theorem ray_C (z : B → Bool) (r : R) :
    ray z (C r) = Polynomial.C r := by
  simp [ray,DegreeComponent.scale]

omit [Fintype B] in
theorem ray_eval (z : B → Bool) (P : MvPolynomial (Vars B) R) (t : R) :
    (ray z P).eval t = eval (fun ib => t*pin z ib) P := by
  have he : (Polynomial.evalRingHom t).comp (ray z) = eval (fun ib => t*pin z ib) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ray,DegreeComponent.scale]
    · intro ib
      rw [RingHom.comp_apply,eval_X,ray_X]
      change (Polynomial.C (pin z ib)*Polynomial.X).eval t = t*pin z ib
      simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      exact mul_comm _ _
  exact DFunLike.congr_fun he P

omit [Fintype B] in
theorem ray_degree (z : B → Bool) (P : MvPolynomial (Vars B) R) :
    (ray z P).natDegree ≤ P.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [ray_coefficient,homogeneousComponent_eq_zero k P hk,map_zero]

theorem Covers.ray_divisible {P : MvPolynomial (Vars B) R}
    (h : Covers Finset.univ P) (z : B → Bool) :
    Polynomial.X^Fintype.card B ∣ ray z P := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro k hk
  rw [ray_coefficient,h.low_component_zero hk,map_zero]

variable [DecidableEq B]

theorem component_from_formal_rays (P : MvPolynomial (Vars B) R) (c : (B → Bool) → R)
    (hc : Covers Finset.univ P)
    (hr : ∀ z, ray z P = Polynomial.C (c z)*Polynomial.X^Fintype.card B) :
    homogeneousComponent (Fintype.card B) P =
      ∑ z : B → Bool, C (c z)*∏ i : B, X (i,z i) := by
  classical
  have hv (z : B → Bool) : eval (pin z) (homogeneousComponent (Fintype.card B) P)=c z := by
    rw [← ray_coefficient,hr z]
    simp
  simpa only [hv] using covered_homogeneous_pin_expansion
    (homogeneousComponent (Fintype.card B) P) (hc.component _) (homogeneousComponent_isHomogeneous _ _)

variable {F : Type*} [Field F]

omit [DecidableEq B] in
theorem quotient_ray_degree (P : MvPolynomial (Vars B) F) (z : B → Bool)
    (Q : Polynomial F) (hq : ray z P = Polynomial.X^Fintype.card B*Q) (D : ℕ)
    (hD : P.totalDegree ≤ D) : Q.natDegree ≤ D-Fintype.card B := by
  by_cases hQ : Q=0
  · simp [hQ]
  · have hdeg := (ray_degree z P).trans hD
    rw [hq,Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hQ,
      Polynomial.natDegree_X_pow] at hdeg
    omega

omit [DecidableEq B] in
theorem ray_from_nonzero_scales (P : MvPolynomial (Vars B) F) (z : B → Bool) (c : F)
    (hc : Covers Finset.univ P) (D : ℕ) (hD : P.totalDegree ≤ D)
    (S : Finset F) (hS : ∀ t ∈ S, t≠0) (hcard : D-Fintype.card B < S.card)
    (heval : ∀ t ∈ S, eval (fun ib => t*pin z ib) P=t^Fintype.card B*c) :
    ray z P = Polynomial.C c*Polynomial.X^Fintype.card B := by
  obtain ⟨Q,hQ⟩ := hc.ray_divisible z
  have hdeg := quotient_ray_degree P z Q hQ D hD
  have hvals (t : F) (ht : t∈S) : Q.eval t=c := by
    have hh := heval t ht
    rw [← ray_eval,hQ,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ (hS t ht)) hh
  have hz : Q-Polynomial.C c=0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
      (fun t ht => by simp [hvals t ht])
      (((Polynomial.natDegree_sub_le _ _).trans (max_le hdeg (by simp))).trans_lt hcard)
  rw [sub_eq_zero.mp hz,mul_comm] at hQ
  exact hQ

/-- The scale set may depend on the assignment. There are no field-size
or characteristic-zero assumptions, only the specified distinct nonzeros. -/
theorem component_from_nonzero_scales (P : MvPolynomial (Vars B) F)
    (c : (B → Bool) → F) (hc : Covers Finset.univ P) (D : ℕ) (hD : P.totalDegree ≤ D)
    (S : (B → Bool) → Finset F)
    (hS : ∀ z t, t∈S z → t≠0) (hcard : ∀ z, D-Fintype.card B < (S z).card)
    (heval : ∀ z t, t∈S z → eval (fun ib => t*pin z ib) P=t^Fintype.card B*c z) :
    homogeneousComponent (Fintype.card B) P =
      ∑ z : B → Bool, C (c z)*∏ i : B, X (i,z i) := by
  exact component_from_formal_rays P c hc
    (fun z => ray_from_nonzero_scales P z (c z) hc D hD (S z) (hS z) (hcard z) (heval z))

theorem component_from_infinite_scales (P : MvPolynomial (Vars B) F)
    (c : (B → Bool) → F) (hc : Covers Finset.univ P)
    (heval : ∀ z, Set.Infinite {t : F |
      eval (fun ib => t*pin z ib) P=t^Fintype.card B*c z}) :
    homogeneousComponent (Fintype.card B) P =
      ∑ z : B → Bool, C (c z)*∏ i : B, X (i,z i) := by
  apply component_from_formal_rays P c hc
  intro z
  apply Polynomial.eq_of_infinite_eval_eq
  simpa only [ray_eval,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,mul_comm (c z)] using heval z

/-- A fully charged extraction from the original indexed program, with all
shared registers retained and no coefficient oracle among the instructions. -/
theorem certified_pin_circuit {n : ℕ} (p : Program (ArithGate (Vars B) F) n)
    (o : Fin n) (c : (B → Bool) → F) (hlabel : labels p o=Finset.univ)
    (D : ℕ) (hD : (p.formal.values X o).totalDegree ≤ D)
    (S : (B → Bool) → Finset F)
    (hS : ∀ z t, t∈S z → t≠0) (hcard : ∀ z, D-Fintype.card B < (S z).card)
    (heval : ∀ z t, t∈S z →
      p.values (fun ib => t*pin z ib) o=t^Fintype.card B*c z) :
    ∃ Ckt : TreeDescent.Circuit F (Vars B) Unit,
      Ckt.gates ≤ 2*n*(Fintype.card B+1)^2 ∧
      Ckt.evalMap C X () = ∑ z : B → Bool, C (c z)*∏ i : B, X (i,z i) := by
  have hc : Covers Finset.univ (p.formal.values X o) := by
    simpa only [hlabel] using labels_sound p o
  refine ⟨HomogeneousCompilation.extract (Fintype.card B) p o,
    HomogeneousCompilation.extract_cost _ _ _,?_⟩
  rw [HomogeneousCompilation.extract_polynomial]
  apply component_from_nonzero_scales _ c hc D hD S hS hcard
  intro z t ht
  rw [formal_output]
  exact heval z t ht

#print axioms ray_eval
#print axioms component_from_formal_rays
#print axioms component_from_nonzero_scales
#print axioms component_from_infinite_scales
#print axioms certified_pin_circuit

end Paper7.BlockCover
