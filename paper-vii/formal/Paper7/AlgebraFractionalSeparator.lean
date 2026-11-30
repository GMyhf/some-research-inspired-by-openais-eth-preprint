import Paper7.FinitePrecisionFractional
import Paper7.AlgebraIntegerSeparator

/-! An integer equation on the genuine bounded circuit image over the complex
numbers also holds on its image over every field of characteristic zero.
Fraction-field approximations to integer coefficient vectors then give an
ideal divisibility in the original valuation ring. -/

noncomputable section
namespace Paper7.RadixGrid.FractionalTop
open MvPolynomial NativeTopology EuclideanCuts
open scoped Classical

variable {I J : Type} {m T : ℕ} {K : Type} [Field K] [CharZero K]

private theorem cast_evaluation (x : I → ℚ) (P : MvPolynomial I ℚ) :
    algebraMap ℚ K (eval x P) = aeval (fun i => (x i : K)) P := by
  change (algebraMap ℚ K) (aeval x P) = _
  rw [map_aeval]
  rfl

private theorem rational_evaluation (y : J → K) (A : MvPolynomial J ℤ) :
    aeval y (MvPolynomial.map (Int.castRingHom ℚ) A) = aeval y A := by
  change eval₂ (algebraMap ℚ K) y (MvPolynomial.map (Int.castRingHom ℚ) A) =
    eval₂ (algebraMap ℤ K) y A
  rw [eval₂_map, show (algebraMap ℚ K).comp (Int.castRingHom ℚ) = algebraMap ℤ K from Subsingleton.elim _ _]

theorem transfer (u : J → (Fin m →₀ ℕ)) (A : MvPolynomial J ℤ)
    (over_complex : ∀ y ∈ coordinateOutputs ℂ m T u, aeval y A = 0)
    (y : J → K) (source : y ∈ coordinateOutputs K m T u) : aeval y A = 0 := by
  let Q := MvPolynomial.map (Int.castRingHom ℚ) A
  have identity_ (g : Shapes m T) : eval₂Hom C (fun j => parameter g.2 (u j)) Q = 0 := by
    apply MvPolynomial.funext
    intro x
    change eval x _ = 0
    apply (algebraMap ℚ ℂ).injective
    rw [map_zero, cast_evaluation, pull_eval]
    apply (rational_evaluation _ A).trans
    apply over_complex
    exact (parameterized u).mpr ⟨g, fun i => (x i : ℂ), fun _ => rfl⟩
  obtain ⟨g, t, ht⟩ := (parameterized u).mp source
  rw [← rational_evaluation y A, show y = (fun j => aeval t (parameter g.2 (u j))) from funext ht]
  change aeval (fun j => aeval t (parameter g.2 (u j))) Q = 0
  rw [← pull_eval, identity_, map_zero]

private theorem integer_eval_map {B D : Type} [CommRing B] [CommRing D] (f : B →+* D)
    (x : J → B) (A : MvPolynomial J ℤ) : f (aeval x A) = aeval (fun j => f (x j)) A := by
  rw [map_aeval]
  change eval₂Hom _ _ A = eval₂Hom (algebraMap ℤ D) _ A
  rw [show f.comp (algebraMap ℤ B) = algebraMap ℤ D from Subsingleton.elim _ _]

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra O K] [IsFractionRing O K]

omit [CharZero K] [IsDomain O] [IsDiscreteValuationRing O] in
theorem divisibility (π : O) (h : ℕ) (z : J → ℤ) (A : MvPolynomial J ℤ)
    (y : J → K) (agreement : ∀ j, SmallBall.DivAt π h (y j - (z j : K)))
    (vanish : aeval y A = 0) : π ^ h ∣ ((eval z A : ℤ) : O) := by
  choose c hc using agreement
  let x (j : J) : O := (z j : O) + π^h * c j
  have hx : (fun j => algebraMap O K (x j)) = y := by
    funext j
    simp only [x, map_add, map_intCast]
    rw [← hc]
    ring
  have zero : aeval x A = 0 := by
    apply IsFractionRing.injective O K
    rw [integer_eval_map, map_zero]
    rw [hx, vanish]
  let M := Ideal.span ({π^h} : Set O)
  let r := Ideal.Quotient.mk M
  have killed : r (π^h) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have equal : (fun j => r (x j)) = (fun j => (z j : O ⧸ M)) := by
    funext j
    simp [x, map_add, map_mul, killed]
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := M)).mp
  have eq := congrArg r zero
  rw [map_zero, integer_eval_map] at eq
  change aeval (fun j => r (x j)) A = 0 at eq
  rw [equal] at eq
  change r ((eval z A : ℤ) : O) = 0
  rw [map_intCast]
  exact (integer_eval_map (Int.castRingHom (O ⧸ M)) z A).trans eq

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem separator (π : O) (h : ℕ) (u : J → (Fin m →₀ ℕ)) (z : J → ℤ) (A : MvPolynomial J ℤ)
    (over_complex : ∀ y ∈ coordinateOutputs ℂ m T u, aeval y A = 0)
    (y : J → K) (source : y ∈ coordinateOutputs K m T u)
    (agreement : ∀ j, SmallBall.DivAt π h (y j - (z j : K))) : π^h ∣ ((eval z A : ℤ) : O) :=
  divisibility π h z A y agreement (transfer u A over_complex y source)

theorem ceiling (π : O) (irreducible : Irreducible π) (h : ℕ)
    (u : J → (Fin m →₀ ℕ)) (z : J → ℤ) (A : MvPolynomial J ℤ)
    (over_complex : ∀ y ∈ coordinateOutputs ℂ m T u, aeval y A = 0)
    (y : J → K) (source : y ∈ coordinateOutputs K m T u)
    (agreement : ∀ j, SmallBall.DivAt π h (y j - (z j : K))) :
    (h : ℕ∞) ≤ IsDiscreteValuationRing.addVal O ((eval z A : ℤ) : O) := by
  have le := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
    (separator π h u z A over_complex y source agreement)
  rwa [irreducible.addVal_pow] at le

theorem uniform_image (π : O) (irreducible : Irreducible π)
    (u : J → (Fin m →₀ ℕ)) (z : J → ℤ)
    (unbounded : ∀ h : ℕ, ∃ y : J → K, y ∈ coordinateOutputs K m T u ∧
      ∀ j, SmallBall.DivAt π h (y j - (z j : K))) :
    Border (coordinateOutputs ℂ m T u) (fun j => (z j : ℂ)) := by
  by_contra outside
  obtain ⟨A, nz, over⟩ := integer_separator u z outside
  have nzo : ((eval z A : ℤ) : O) ≠ 0 := by
    intro eq
    have hz := congrArg (algebraMap O K) eq
    simp only [map_intCast, map_zero, Int.cast_eq_zero] at hz
    exact nz hz
  obtain ⟨n, assoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible nzo irreducible
  obtain ⟨y, source, agreement⟩ := unbounded (n+1)
  have dvd := (separator π (n+1) u z A over y source agreement).trans assoc.dvd
  exact Nat.not_succ_le_self n ((pow_dvd_pow_iff irreducible.ne_zero irreducible.not_isUnit).mp dvd)

end Paper7.RadixGrid.FractionalTop

#print axioms Paper7.RadixGrid.FractionalTop.transfer
#print axioms Paper7.RadixGrid.FractionalTop.separator
#print axioms Paper7.RadixGrid.FractionalTop.uniform_image
