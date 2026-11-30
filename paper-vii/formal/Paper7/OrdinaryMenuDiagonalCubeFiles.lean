import Paper7.OrdinaryMenuDiagonalSignedCount
import Paper7.OrdinaryMenuDiagonalOrderedWord

/-! The same ordinary counting verifier reads the declared chronological
formula at every real public order and for every old permission array.
No negative permission or nondistinguished positive copy is fixed. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.CubeFiles
open DefinitionalCNF OrdinaryPermissions GlobalParityCompleteHost GlobalParitySignedModels
open OrdinaryMenuPublic NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] form GlobalParitySignedHost.raw

def formula (d K:ℕ) (s:Chronological.signs d K):CNFPad.Job:=
  ⟨_,form d (w d) K s,(GlobalParityHostBounds.formed d K s).2.1⟩

theorem posted (d K k:ℕ) (clock:K=PhysicalCells.printedK (d+1))
    (s:Chronological.signs d K) (on_:Chronological.dimension d=k+2):
    (Nat.card (model (formula d K s).F)).testBit 0=Chronological.posted d k K on_ clock s:=
  (Chronological.value d k K on_ clock s).symm

theorem declared:∃F:Input→ℕ,SharpP F ∧ ∀(d k:ℕ)(s:Chronological.signs d (PhysicalCells.printedK (d+1)))
    (on_:Chronological.dimension d=k+2),
    (F (Fields.word (LiteralFiles.source (formula d _ s)))).testBit 0=Chronological.posted d k _ on_ rfl s:=by
  obtain ⟨F,member,law⟩:=CNFLanguage.count
  refine ⟨F,member,?_⟩
  intro d k s on_
  exact (congrArg (fun n:ℕ=>n.testBit 0) (law (formula d _ s))).trans (posted d _ k rfl s on_)

end Paper7.OrdinaryMenuDiagonal.CubeFiles
#print axioms Paper7.OrdinaryMenuDiagonal.CubeFiles.posted
#print axioms Paper7.OrdinaryMenuDiagonal.CubeFiles.declared
