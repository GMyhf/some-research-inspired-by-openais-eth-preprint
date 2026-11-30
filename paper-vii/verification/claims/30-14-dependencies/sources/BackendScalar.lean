import Paper7.NativeDfsRootBaseRing

/-! Tie the seven-field direct evaluator to semantic base-ring rows. The
proof requires pointwise ordered row equality over the actual finite stars;
it does not ask for equality of the entire packed reply as a premise. -/
noncomputable section
namespace Paper7.DiagonalCompose
open NativeDfsActive.Direct NativeDfsLeaf NativeDfsLeaf.RootWord
open MainReconstruction NativeDfsLagrange.Original PermissionCoordinateInput
open PermissionJetRingRegisters Polynomial
open scoped BigOperators Polynomial

private def constJet {R : Type} [CommRing R] (ell : Nat) : R →+* Jet R ell :=
  (takeJet ell).comp Polynomial.C

private theorem input_one (w ell : Nat) (one : ell=1)
    (xs : Nat → FinitePrecision.Word w) :
    RootWord.input w ell xs = constJet ell (xs 0) := by
  subst ell
  change takeJet 1 (JetEntrances.representative (fun i : Fin 1 => xs i.val)) =
    takeJet 1 (Polynomial.C (xs 0))
  apply congrArg (takeJet 1)
  simp [JetEntrances.representative, Polynomial.monomial_zero_left]

private theorem coeff_const {R : Type} [CommRing R] (ell : Nat) (one : ell=1) (a : R) :
    AlgebraCapacity.quotientCoeff (Polynomial.monic_X_pow ell) 0 (constJet ell a)=a := by
  subst ell
  change ((AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow 1))
    (AdjoinRoot.mk (Polynomial.X^1) (Polynomial.C a))).coeff 0 = a
  rw [AdjoinRoot.modByMonicHom_mk, pow_one, Polynomial.modByMonic_X]
  simp

def Problem.scalarContraction (h : Problem) : FinitePrecision.Word h.g.p :=
  NativeNetwork.contraction (fromPorts h.g.x h.g.y
    (fun v bits => h.entry (Fin.castAdd h.g.H v) bits 0)
    (fun v bits => h.entry (Fin.natAdd h.g.V v) bits 0))

theorem direct_scalar_answer (h : Problem) (one : h.g.ell=1) :
    h.answer = NativeBinary.encode h.g.p (Problem.scalarContraction h) := by
  have lift_ : h.original = constJet h.g.ell (Problem.scalarContraction h) := by
    unfold Problem.original Problem.scalarContraction
    rw [map_network]
    apply congrArg (fun z => NativeNetwork.contraction z)
    apply congrArg₂ (fromPorts h.g.x h.g.y)
    · funext v bits
      exact input_one _ _ one _
    · funext v bits
      exact input_one _ _ one _
  rw [Problem.original_answer, lift_]
  unfold words
  rw [show List.range h.g.ell = [0] by simp [one]]
  simp only [List.flatMap_singleton, coeff_const _ one]

#print axioms direct_scalar_answer
end Paper7.DiagonalCompose
