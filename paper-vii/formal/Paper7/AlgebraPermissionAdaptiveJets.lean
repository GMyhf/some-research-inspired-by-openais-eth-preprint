import Paper7.AlgebraPermissionAdaptivePrice
import Paper7.AlgebraTwoReadouts

/-! The printed direct MAIN jets and Appendix D products on the actual
adaptive branch, including branch-specific public coefficients. -/

namespace Paper7.PermissionAdaptiveJets

open Finset Polynomial CopyCuts TwoPrinted HeavyWords RouteBias TwoSchedule TwoReadouts
open PermissionBundleFrame PermissionProbeTranscript
open scoped BigOperators Polynomial Classical

variable {N u v d b : ℕ} {A R L F : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [CommRing R] [Field L] [Field F] {root : Fin N} {seed : Pins N→Bool}
  (g : Layouts u v A root seed) (U:Fin (u+1)→Finset A) (V:Fin (v+1)→Finset (Fin 64))

noncomputable abbrev cuts := cut (mainOwner g) (appendixOwner g) U V

noncomputable def scalarTerm (D : Scalar g L) : Term (cuts g U V) L where
  atCut := .inr D.coord
  scale := D.scale
  yes := JetEntrances.half (fun p => appendixOwner g p D.coord) (V D.coord) D.group true
  no := JetEntrances.half (fun p => appendixOwner g p D.coord) (V D.coord) D.group false

omit [Fintype A] [Nonempty A] in
theorem scalar_exact (D : Scalar g L) (x : Ports N → Bool) :
    work (cuts g U V) (scalarTerm g U V D) x = scalarValue g D x := by
  simpa only [work, scalarValue, scalarTerm, mul_assoc] using congrArg (D.scale * ·)
    (JetEntrances.split (fun p => appendixOwner g p D.coord) (V D.coord) D.group x)

noncomputable def jetTerm {J : ℕ} (M : Jet g L J) (i : Fin J) : Term (cuts g U V) L where
  atCut := .inl M.coord
  scale := 1
  yes x := (JetEntrances.half (fun p => mainOwner g p M.coord) (U M.coord) M.group true x).coeff i.val
  no y := JetEntrances.response M.weight
    (JetEntrances.half (fun p => mainOwner g p M.coord) (U M.coord) M.group false y) i

omit [Nonempty A] in
theorem jet_exact {J : ℕ} (M : Jet g L J) (x : Ports N → Bool) :
    (∑ i : Fin J, work (cuts g U V) (jetTerm g U V M i) x) = jetValue g M x := by
  unfold work jetTerm jetValue
  simp only [one_mul]
  rw [← JetEntrances.bilinear]
  exact congrArg (JetEntrances.read M.weight)
    (JetEntrances.split (fun p => mainOwner g p M.coord) (U M.coord) M.group x)


variable (J : Fin b → ℕ) (D : Fin d → Scalar g L) (M : (j : Fin b) → Jet g L (J j))

noncomputable def term (index : Index d J) : Term (cuts g U V) L :=
  match index with
  | .inl i => scalarTerm g U V (D i)
  | .inr ⟨j, i⟩ => jetTerm g U V (M j) i

omit [Nonempty A] in
theorem assembled (x : Ports N → Bool) :
    (∑ t : Index d J, work (cuts g U V) (term g U V J D M t) x) =
      (∑ i, scalarValue g (D i) x) + ∑ j, jetValue g (M j) x := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun i _ => scalar_exact g U V (D i) x))
    (sum_congr rfl (fun j _ => jet_exact g U V (M j) x))

def price (N u v d : ℕ) {b : ℕ} (J : Fin b → ℕ) : ℚ :=
  d * (1 / (2 : ℚ) ^ margin (N / 20) (v + 1)) +
    ∑ j, J j * (1 / (2 : ℚ) ^ margin (N / 20) (u + 1))

omit [Nonempty A] in
theorem grouped : (∑ t : Index d J, 1 / (2 : ℚ) ^ TwoSchedule.margin (N/20) (RouteBias.width (term g U V J D M t).atCut)) = price N u v d J := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [term, scalarTerm, jetTerm, width, Sum.elim_inl, Sum.elim_inr, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, price]

variable {O:Type} {P:Program (Edge N) (PhysicalCells.printedK N) O}
  {hist:Frame (Edge N) (PhysicalCells.printedK N)×O}
  (w:PermissionAdaptiveWitness.Choice P hist root (cuts g U V) (fun q=>TwoSchedule.margin (N/20) (RouteBias.width q)))

omit [Nonempty A] in
theorem branch (φ:R→+*L) (ψ:R→+*F) (inj:Function.Injective φ) (out:(Ports N→Bool)→R)
    (row:∀x,inspect P blank x=hist → φ (out x)=(∑i,scalarValue g (D i) x)+∑j,jetValue g (M j) x) :
    (((2:F)=0) → (∀x,inspect P blank x=hist → ψ (out x)=(countCNF root x:F)) → 1≤price N u v d J) ∧
    ((∀x,inspect P blank x=hist → countCNF root x≤1 → ψ (out x)=(countCNF root x:F)) →
      (w.kept.card.choose (w.kept.card/2):ℚ)/2^w.kept.card≤price N u v d J) := by
  let t := term g U V J D M
  have total (x:Ports N→Bool) (h:inspect P blank x=hist) : φ (out x)=∑i,work (cuts g U V) (t i) x :=
    (row x h).trans (assembled g U V J D M x).symm
  have proof := PermissionAdaptivePrice.scalar w φ ψ inj out t total
  exact ⟨fun two h=>(proof.1 two h).trans_eq (grouped g U V J D M),fun h=>(proof.2 h).trans_eq (grouped g U V J D M)⟩

#print axioms assembled
#print axioms grouped
#print axioms branch
end Paper7.PermissionAdaptiveJets
