import Paper7.OrdinaryMenuDiagonalLiteralFrozen
import Paper7.OrdinaryMenuDiagonalParity

/-! Fixed loopless Hamiltonian permission files, using the original
lexicographic row/literal position enumeration and the actual public
padding order, witness the complete designated parity language. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Language
open NativeNetwork NativePackets SourceSeats FinitePrecision SourceFormula CNFCloning OrdinaryPermissions
open OrdinaryMenuPublic OrdinaryMenuDiagonal.Literal OrdinaryMenuDiagonal.Literal.Geometry ModeLabels
open DegreeThreeHamiltonian DegreeThreeHamiltonian.SharpMembership NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
namespace Instance
private def positionOrder {X:Type} (F:DefinitionalCNF.CNF X):Order (Position F):=
  (Order.fin F.length).sig (fun c=>Order.fin F[c].length)
attribute [local irreducible] Instance.formula
def ports (p:Instance):Order (Position p.shell):=positionOrder p.shell
def named (p:Instance) (k:ℕ) (active:p.dimension=k+2):=
  Geometry.named p.shell k active p.ports
def literalChild (p:Instance) (k:ℕ) (active:p.dimension=k+2) (z:F₂):F₂:=
  let H:=p.named k active
  contraction (SelectedRecurrence.childNet (symbols 0) (by omega:0<H.k+2) (origin (H.k+2)+1) z
    (H.exposed p.actual p.incidence) (H.exposingOwners p.actual p.incidence 0) (ZeroMode.empty _ 0 0) (γ H.k 0))
theorem literal_parity (p:Instance) (k:ℕ) (active:p.dimension=k+2) (z:F₂):
    p.literalChild k active z=(Nat.card p.host.Cycles:F₂):=by
  let H:=p.named k active
  change contraction (SelectedRecurrence.childNet (symbols 0) (by omega : 0<H.k+2) (origin (H.k+2)+1) z
    (H.exposed p.actual p.incidence) (H.exposingOwners p.actual p.incidence 0) (ZeroMode.empty _ 0 0) (γ H.k 0))=_
  rw [NativeRename.returns]
  exact p.child_value k active z
def literalDesignation (p:Instance) (z:F₂):F₂:=
  if h:2≤p.dimension then p.literalChild (p.dimension-2) (by omega) z else (Nat.card p.host.Cycles:F₂)
theorem literal_agrees (p:Instance) (z:F₂):p.literalDesignation z=p.designation z:=by
  rw [designation_eq];unfold literalDesignation;split
  · exact literal_parity ..
  · rfl
end Instance
theorem literal_complete:∃F:Input→ℕ,SharpP F ∧
    (∀p:Instance,∀z:F₂,(F (Fields.word p.host.raw):F₂)=p.literalDesignation z) ∧
    ∀f:Input→ℕ,SharpP f→∃p:Input→Instance,Prints Fields.bits (fun x=>(p x).host.raw) ∧
      ∀x,Regular.Matrix.admissible (p x).host ∧ ∀z:F₂,(p x).literalDesignation z=(f x:F₂):=by
  obtain ⟨F,member,evaluated,hard⟩:=complete
  refine ⟨F,member,fun p z=>(evaluated p z).trans (p.literal_agrees z).symm,?_⟩
  intro f hf
  obtain ⟨p,files,law⟩:=hard f hf
  exact ⟨p,files,fun x=>⟨(law x).1,fun z=>((p x).literal_agrees z).trans ((law x).2 z)⟩⟩
end Paper7.OrdinaryMenuDiagonal.Language
#print axioms Paper7.OrdinaryMenuDiagonal.Language.Instance.literal_parity
#print axioms Paper7.OrdinaryMenuDiagonal.Language.literal_complete
