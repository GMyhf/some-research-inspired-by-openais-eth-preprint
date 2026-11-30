import Paper7.AlgebraFractionalTopTrace
import Paper7.AlgebraFractionalSeparator
import Paper7.RationalChargedCompiler

/-! Source-level A4 in characteristic zero. The selected trace is an actual
successful execution on the mixed digit grid. Its top-degree coefficients
come from one bounded circuit over the given fraction field and obey every
integer equation valid on the corresponding complex circuit image. -/

noncomputable section
namespace Paper7.RadixGrid.FractionalTop
open MvPolynomial NativeTopology
open scoped BigOperators Classical

variable {m q : ℕ} {I J O K : Type} [Fintype I]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [CharZero K]
  [Algebra O K] [IsFractionRing O K]

abbrev error (P : MvPolynomial (Fin m) K) (H : MvPolynomial (Fin m) ℤ) :=
  P - MvPolynomial.map (Int.castRingHom K) H

def budget (C d : ℕ) : ℕ := 36*C + 22 + 5*(d+1).size

/-- The error-degree cap (8) may hold only on bad traces. The separately
bounded degree of the shadow is used for the last degree extraction. -/
theorem original (hq : 1 < q) (π : O) (irr : Irreducible π) (digit : Fin q → O)
    (digit0 : digit (digitIndex q hq 0) = 0)
    (distinct : Function.Injective (fun r => IsLocalRing.residue O (digit r)))
    (b d h D k p : ℕ) (hh : 0 < h)
    (precision : b*d+h+k*D+factorialLoss q (Fintype.card I*D/q^k) ≤ p)
    (tr : I → RationalCharged.Trace (Fin m) K) (P : I → MvPolynomial (Fin m) K)
    (H : MvPolynomial (Fin m) ℤ) (degree : ∀ t, (P t).totalDegree ≤ d)
    (formal : ∀ t, (tr t).compiled.num = P t * (tr t).compiled.den)
    (cap : ∀ t, (∃ α, order α ≤ d ∧ ¬SmallBall.DivAt π h (coeff α (error (P t) H))) →
      ∀ c Q, FractionPrimitive π b (error (P t) H) c Q → ¬SmallBall.DivAt π (b*d+h) c →
        (MvPolynomial.map (IsLocalRing.residue O) Q).totalDegree ≤ D)
    (selector : (Fin m → ℕ) → (Fin m → ℕ) → I)
    (realized : ∀ t, ∃ i j, (∀ s, i s < q^k) ∧ (∑ s, j s) ≤ Fintype.card I*D/q^k ∧ selector i j = t)
    (works : ∀ i j, (∀ s, i s < q^k) → (∑ s, j s) ≤ Fintype.card I*D/q^k →
      let x (s : Fin m) := algebraMap O K (π^b*(node q hq π digit (i s)+π^k*node q hq π digit (j s)))
      (∃ y : K, (tr (selector i j)).run x = some y) ∧
        SmallBall.DivAt π p (eval x (error (P (selector i j)) H)))
    (u : J → (Fin m →₀ ℕ)) (layer : ∀ j, (u j).degree = d) :
    ∃ t i j, (∀ s, i s < q^k) ∧ (∑ s, j s) ≤ Fintype.card I*D/q^k ∧ selector i j = t ∧
      let y (a : J) := coeff (u a) (P t)
      let z (a : J) := coeff (u a) H
      y ∈ coordinateOutputs K m (budget (tr t).cost d) u ∧
      (∀ a, SmallBall.DivAt π h (y a - (z a : K))) ∧
      ∀ A : MvPolynomial J ℤ,
        (∀ v ∈ coordinateOutputs ℂ m (budget (tr t).cost d) u, aeval v A = 0) →
        π^h ∣ ((eval z A : ℤ) : O) := by
  obtain ⟨t,i,j,hi,hj,hsel,hjet⟩ := fractional_trace_jet hq π irr digit digit0 distinct
    b d h D k p hh precision (fun t => error (P t) H) cap selector realized
    (fun i j hi hj => (works i j hi hj).2)
  let x (s : Fin m) := algebraMap O K (π^b*(node q hq π digit (i s)+π^k*node q hq π digit (j s)))
  obtain ⟨v, hv⟩ := (works i j hi hj).1
  rw [hsel] at hv
  obtain ⟨n, size, B, o, HB⟩ := bounded_trace (tr t).compiled (P t) d (degree t) (formal t)
    x v ((tr t).compiled_run x v hv)
  have member : (fun a => coeff (u a) (P t)) ∈ coordinateOutputs K m (budget (tr t).cost d) u := by
    refine ⟨n, ?_, B, o, fun a => ?_⟩
    · rw [RationalCharged.Trace.compiled_cost] at size
      unfold budget; omega
    · have eq := congrArg (coeff (u a)) HB
      simp only [coeff_homogeneousComponent, layer] at eq
      exact eq.symm
  have agreement (a : J) : SmallBall.DivAt π h (coeff (u a) (P t) - ((coeff (u a) H : ℤ) : K)) := by
    have deg : order (u a) = d := by simpa only [order, Finsupp.degree_eq_sum] using layer a
    simpa only [error, coeff_sub, coeff_map, Int.coe_castRingHom] using hjet (u a) deg.le
  exact ⟨t,i,j,hi,hj,hsel,member,agreement,fun A over => separator π h u _ A over _ member agreement⟩

end Paper7.RadixGrid.FractionalTop

#print axioms Paper7.RadixGrid.FractionalTop.original
