import Paper7.OrdinaryMenuPaddedOwnedSource
import Paper7.AlgebraTwoReadouts
import Paper7.AlgebraPermissionMixedPrecision

/-! Complete scalar and jet values on the actual owner maps of an arbitrary
printed permission host. The count correspondence never identifies layouts. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.OwnedReadout
open Finset Filter Polynomial RouteBias TwoSchedule TwoLayouts TwoPrinted CopyCuts HeavyWords
open scoped BigOperators Polynomial Classical Topology
variable {N u v d b : ℕ} {A R L F : Type}
  [Fintype A] [DecidableEq A] [Nonempty A] [CommRing R] [Field L] [Field F]
  {root : Fin N}
local instance (N : ℕ) : Nonempty (Fin (PhysicalCells.printedK N)) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)
variable (xm : Ports N → Word u A) (yd : Ports N → Word v (Fin 64))

structure Scalar (y : Ports N → Word v (Fin 64)) (L : Type) where
  coord : Fin (v + 1)
  scale : L
  group : (a : Fin 64) → ({p : Ports N // y p coord = a} → Bool) → L

structure Jet (x : Ports N → Word u A) (L : Type) [Semiring L] (J : ℕ) where
  coord : Fin (u + 1)
  weight : Fin J → L
  group : (a : A) → ({p : Ports N // x p coord = a} → Bool) → Polynomial L

def scalarValue (D:Scalar yd L) (a:Ports N→Bool):L:=
  D.scale*∏label,D.group label (fun p=>a p.val)
noncomputable def jetValue {J:ℕ} (M:Jet xm L J) (a:Ports N→Bool):L:=
  JetEntrances.read M.weight (∏label,M.group label (fun p=>a p.val))

variable (z : Choice (TwoPrinted.fit N) xm yd (margins N 3840))

noncomputable abbrev cuts := RouteBias.cut xm yd z.left z.right

noncomputable def scalarTerm (D : Scalar yd L) : Term (cuts xm yd z) L where
  atCut := .inr D.coord
  scale := D.scale
  yes := JetEntrances.half (fun p => yd p D.coord) (z.right D.coord) D.group true
  no := JetEntrances.half (fun p => yd p D.coord) (z.right D.coord) D.group false

omit [Fintype A] [Nonempty A] in
theorem scalar_exact (D : Scalar yd L) (x : Ports N → Bool) :
    work (cuts xm yd z) (scalarTerm xm yd z D) x = scalarValue yd D x := by
  simpa only [work, scalarValue, scalarTerm, mul_assoc] using congrArg (D.scale * ·)
    (JetEntrances.split (fun p => yd p D.coord) (z.right D.coord) D.group x)

noncomputable def jetTerm {J : ℕ} (M : Jet xm L J) (i : Fin J) : Term (cuts xm yd z) L where
  atCut := .inl M.coord
  scale := 1
  yes x := (JetEntrances.half (fun p => xm p M.coord) (z.left M.coord) M.group true x).coeff i.val
  no y := JetEntrances.response M.weight
    (JetEntrances.half (fun p => xm p M.coord) (z.left M.coord) M.group false y) i

omit [Nonempty A] in
theorem jet_exact {J : ℕ} (M : Jet xm L J) (x : Ports N → Bool) :
    (∑ i : Fin J, work (cuts xm yd z) (jetTerm xm yd z M i) x) = jetValue xm M x := by
  unfold work jetTerm jetValue
  simp only [one_mul]
  rw [← JetEntrances.bilinear]
  exact congrArg (JetEntrances.read M.weight)
    (JetEntrances.split (fun p => xm p M.coord) (z.left M.coord) M.group x)

abbrev Index (d : ℕ) {b : ℕ} (J : Fin b → ℕ) := Fin d ⊕ (Σ j : Fin b, Fin (J j))
variable (J : Fin b → ℕ) (D : Fin d → Scalar yd L) (M : (j : Fin b) → Jet xm L (J j))

noncomputable def term (index : Index d J) : Term (cuts xm yd z) L :=
  match index with
  | .inl i => scalarTerm xm yd z (D i)
  | .inr ⟨j, i⟩ => jetTerm xm yd z (M j) i

omit [Nonempty A] in
theorem assembled (x : Ports N → Bool) :
    (∑ t : Index d J, work (cuts xm yd z) (term xm yd z J D M t) x) =
      (∑ i, scalarValue yd (D i) x) + ∑ j, jetValue xm (M j) x := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun i _ => scalar_exact xm yd z (D i) x))
    (sum_congr rfl (fun j _ => jet_exact xm yd z (M j) x))

def price (N u v d : ℕ) {b : ℕ} (J : Fin b → ℕ) : ℚ :=
  d * (1 / (2 : ℚ) ^ margin (N / 6) (3840 * (v + 1))) +
    ∑ j, J j * (1 / (2 : ℚ) ^ margin (N / 6) (3840 * (u + 1)))

omit [Nonempty A] in
theorem grouped : (∑ t : Index d J, 1 / (2 : ℚ) ^ margins N 3840 (term xm yd z J D M t).atCut) = price N u v d J := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [term, scalarTerm, jetTerm, margins, RouteBias.width, Sum.elim_inl, Sum.elim_inr, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, price]

variable (value:(Ports N→Bool)→ℕ) (count_:∀a,value a=countCNF root a)
variable (φ : R →+* L) (ψ : R →+* F) (inj : Function.Injective φ) (out : (Ports N → Bool) → R)
  (sums : ∀ x, φ (out x) = (∑ i, scalarValue yd (D i) x) + ∑ j, jetValue xm (M j) x)

omit [Nonempty A] in
include z inj sums count_ in
theorem price_on_choice (large : 2 ≤ N) :
    (((2 : F) = 0) → (∀ x, ψ (out x) = (value x : F)) → 1 ≤ price N u v d J) ∧
    ((∀ x, value x ≤ 1 → ψ (out x) = (value x : F)) →
      1 / ((N / 6 : ℕ) + 1 : ℚ) ≤ price N u v d J) := by
  let t := term xm yd z J D M
  have sum (x : Ports N → Bool) : φ (out x) = ∑ j, work (cuts xm yd z) (t j) x :=
    (sums x).trans (assembled xm yd z J D M x).symm
  have cap (j : Index d J) : margins N 3840 (t j).atCut ≤ N / 6 := Nat.div_le_self ..
  constructor
  · intro two exactCount
    simp only [count_] at exactCount
    have cost := SixFactors.count (SixPorts.source (TwoPrinted.fit N) z.labels z.copies)
      (fun i => (z.copies i).2) (margins N 3840) z.margin root large φ ψ inj out t sum two exactCount
    exact (TwoPrices.rank_one (N / 6) (fun j => margins N 3840 (t j).atCut) cap cost).trans_eq (grouped xm yd z J D M)
  · intro decision
    simp only [count_] at decision
    have cost := SixFactors.decision (SixPorts.source (TwoPrinted.fit N) z.labels z.copies)
      (fun i => (z.copies i).2) (margins N 3840) z.margin root large φ ψ inj out t sum decision
    exact (TwoPrices.promise_one (N / 6) (fun j => margins N 3840 (t j).atCut) cap cost).trans_eq (grouped xm yd z J D M)

omit [Nonempty A] in
include z inj count_ in
theorem price_mod_two (large : 2 ≤ N) (two : (2 : F) = 0)
    (error : ∀ x, ∃ e : R,
      ((∑ i, scalarValue yd (D i) x) + ∑ j, jetValue xm (M j) x) - φ (out x) = φ (2*e))
    (accurate : ∀ x, ψ (out x) = (value x : F)) :
    1 ≤ price N u v d J := by
  obtain ⟨safe, same, parity⟩ := PermissionMixedPrecision.cancellation φ ψ two out _ error
  exact (price_on_choice xm yd z J D M value count_ φ ψ inj safe same large).1 two
    (fun x => (parity x).trans (accurate x))


def ofOriginalScalar {seed:Pins N→Bool} (g:Layouts u v A root seed)
    (s:TwoReadouts.Scalar g L):Scalar (appendixOwner g) L:=⟨s.coord,s.scale,s.group⟩
def ofOriginalJet {seed:Pins N→Bool} (g:Layouts u v A root seed) {J:ℕ}
    (s:TwoReadouts.Jet g L J):Jet (mainOwner g) L J:=⟨s.coord,s.weight,s.group⟩
omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem original_scalar_value {seed:Pins N→Bool} (g:Layouts u v A root seed)
    (s:TwoReadouts.Scalar g L) (a:Ports N→Bool):
    scalarValue (appendixOwner g) (ofOriginalScalar g s) a=TwoReadouts.scalarValue g s a:=rfl
omit [DecidableEq A] [Nonempty A] in
theorem original_jet_value {seed:Pins N→Bool} (g:Layouts u v A root seed) {J:ℕ}
    (s:TwoReadouts.Jet g L J) (a:Ports N→Bool):
    jetValue (mainOwner g) (ofOriginalJet g s) a=TwoReadouts.jetValue g s a:=rfl

end Paper7.OrdinaryMenuCore.Padded.OwnedReadout
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedReadout.price_on_choice
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedReadout.price_mod_two
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedReadout.original_scalar_value
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedReadout.original_jet_value
