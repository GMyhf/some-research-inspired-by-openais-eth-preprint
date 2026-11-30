import Paper7.OrdinaryMenuPaddedDLayouts
import Paper7.OrdinaryMenuPaddedOriginal
import Paper7.AlgebraTwoReadouts
import Paper7.AlgebraPermissionMixedPrecision

/-! Original complete Appendix D scalars and original linear MAIN jet
readouts on one and the same padded-host restriction. Public coefficients
are in a common lift field and can have either sign. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.ScalarJet
open Finset Filter Polynomial RouteBias TwoSchedule TwoLayouts TwoPrinted CopyCuts
open TwoReadouts
open scoped BigOperators Polynomial Classical Topology
variable {N u v d b fresh : ℕ} {A R L F : Type}
  [Fintype A] [DecidableEq A] [Nonempty A] [CommRing R] [Field L] [Field F]
  {root : Fin N} {seed : Pins N → Bool}
local instance (N : ℕ) : Nonempty (Fin (PhysicalCells.printedK N)) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)
variable (g : Layouts u v A root seed)

variable (z : Choice (TwoPrinted.fit N) (mainOwner g) (appendixOwner g) (margins N 3840))

noncomputable abbrev cuts := RouteBias.cut (mainOwner g) (appendixOwner g) z.left z.right

noncomputable def scalarTerm (D : Scalar g L) : Term (cuts g z) L where
  atCut := .inr D.coord
  scale := D.scale
  yes := JetEntrances.half (fun p => appendixOwner g p D.coord) (z.right D.coord) D.group true
  no := JetEntrances.half (fun p => appendixOwner g p D.coord) (z.right D.coord) D.group false

omit [Fintype A] [Nonempty A] in
theorem scalar_exact (D : Scalar g L) (x : Ports N → Bool) :
    work (cuts g z) (scalarTerm g z D) x = scalarValue g D x := by
  simpa only [work, scalarValue, scalarTerm, mul_assoc] using congrArg (D.scale * ·)
    (JetEntrances.split (fun p => appendixOwner g p D.coord) (z.right D.coord) D.group x)

noncomputable def jetTerm {J : ℕ} (M : Jet g L J) (i : Fin J) : Term (cuts g z) L where
  atCut := .inl M.coord
  scale := 1
  yes x := (JetEntrances.half (fun p => mainOwner g p M.coord) (z.left M.coord) M.group true x).coeff i.val
  no y := JetEntrances.response M.weight
    (JetEntrances.half (fun p => mainOwner g p M.coord) (z.left M.coord) M.group false y) i

omit [Nonempty A] in
theorem jet_exact {J : ℕ} (M : Jet g L J) (x : Ports N → Bool) :
    (∑ i : Fin J, work (cuts g z) (jetTerm g z M i) x) = jetValue g M x := by
  unfold work jetTerm jetValue
  simp only [one_mul]
  rw [← JetEntrances.bilinear]
  exact congrArg (JetEntrances.read M.weight)
    (JetEntrances.split (fun p => mainOwner g p M.coord) (z.left M.coord) M.group x)

abbrev Index (d : ℕ) {b : ℕ} (J : Fin b → ℕ) := Fin d ⊕ (Σ j : Fin b, Fin (J j))
variable (J : Fin b → ℕ) (D : Fin d → Scalar g L) (M : (j : Fin b) → Jet g L (J j))

noncomputable def term (index : Index d J) : Term (cuts g z) L :=
  match index with
  | .inl i => scalarTerm g z (D i)
  | .inr ⟨j, i⟩ => jetTerm g z (M j) i

omit [Nonempty A] in
theorem assembled (x : Ports N → Bool) :
    (∑ t : Index d J, work (cuts g z) (term g z J D M t) x) =
      (∑ i, scalarValue g (D i) x) + ∑ j, jetValue g (M j) x := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun i _ => scalar_exact g z (D i) x))
    (sum_congr rfl (fun j _ => jet_exact g z (M j) x))

def price (N u v d : ℕ) {b : ℕ} (J : Fin b → ℕ) : ℚ :=
  d * (1 / (2 : ℚ) ^ margin (N / 6) (3840 * (v + 1))) +
    ∑ j, J j * (1 / (2 : ℚ) ^ margin (N / 6) (3840 * (u + 1)))

omit [Nonempty A] in
theorem grouped : (∑ t : Index d J, 1 / (2 : ℚ) ^ margins N 3840 (term g z J D M t).atCut) = price N u v d J := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [term, scalarTerm, jetTerm, margins, RouteBias.width, Sum.elim_inl, Sum.elim_inr, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, price]

variable (fixed : Fin fresh → Bool)
variable (φ : R →+* L) (ψ : R →+* F) (inj : Function.Injective φ) (out : (Ports N → Bool) → R)
  (sums : ∀ x, φ (out x) = (∑ i, scalarValue g (D i) x) + ∑ j, jetValue g (M j) x)

omit [Nonempty A] in
include z inj sums in
theorem price_on_choice (large : 2 ≤ N) :
    (((2 : F) = 0) → (∀ x, ψ (out x) = (ordinaryCount root fixed x : F)) → 1 ≤ price N u v d J) ∧
    ((∀ x, ordinaryCount root fixed x ≤ 1 → ψ (out x) = (ordinaryCount root fixed x : F)) →
      1 / ((N / 6 : ℕ) + 1 : ℚ) ≤ price N u v d J) := by
  let t := term g z J D M
  have sum (x : Ports N → Bool) : φ (out x) = ∑ j, work (cuts g z) (t j) x :=
    (sums x).trans (assembled g z J D M x).symm
  have cap (j : Index d J) : margins N 3840 (t j).atCut ≤ N / 6 := Nat.div_le_self ..
  constructor
  · intro two exactCount
    simp only [count_is_original] at exactCount
    have cost := SixFactors.count (SixPorts.source (TwoPrinted.fit N) z.labels z.copies)
      (fun i => (z.copies i).2) (margins N 3840) z.margin root large φ ψ inj out t sum two exactCount
    exact (TwoPrices.rank_one (N / 6) (fun j => margins N 3840 (t j).atCut) cap cost).trans_eq (grouped g z J D M)
  · intro decision
    simp only [count_is_original] at decision
    have cost := SixFactors.decision (SixPorts.source (TwoPrinted.fit N) z.labels z.copies)
      (fun i => (z.copies i).2) (margins N 3840) z.margin root large φ ψ inj out t sum decision
    exact (TwoPrices.promise_one (N / 6) (fun j => margins N 3840 (t j).atCut) cap cost).trans_eq (grouped g z J D M)

omit [Nonempty A] in
include z inj in
theorem price_mod_two (large : 2 ≤ N) (two : (2 : F) = 0)
    (error : ∀ x, ∃ e : R,
      ((∑ i, scalarValue g (D i) x) + ∑ j, jetValue g (M j) x) - φ (out x) = φ (2*e))
    (accurate : ∀ x, ψ (out x) = (ordinaryCount root fixed x : F)) :
    1 ≤ price N u v d J := by
  obtain ⟨safe, same, parity⟩ := PermissionMixedPrecision.cancellation φ ψ two out _ error
  exact (price_on_choice g z J D M fixed φ ψ inj safe same large).1 two
    (fun x => (parity x).trans (accurate x))

end Paper7.OrdinaryMenuCore.Padded.ScalarJet
#print axioms Paper7.OrdinaryMenuCore.Padded.ScalarJet.scalar_exact
#print axioms Paper7.OrdinaryMenuCore.Padded.ScalarJet.jet_exact
#print axioms Paper7.OrdinaryMenuCore.Padded.ScalarJet.price_on_choice
#print axioms Paper7.OrdinaryMenuCore.Padded.ScalarJet.price_mod_two
