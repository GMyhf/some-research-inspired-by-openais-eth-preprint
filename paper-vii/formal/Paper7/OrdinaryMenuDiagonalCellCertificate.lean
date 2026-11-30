import Paper7.OrdinaryMenuExactCellCertificate
import Paper7.OrdinaryMenuDiagonalClassHeight

/-! The hiding and reflected exposing layouts on a single physical
literal CNF both have H_c real wires in every ordered label class. The
computed collision potential of each endpoint-label map is zero. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open SourceSeats ExposureSeats NativeNetwork NativePackets OrdinaryMenuPublic OrdinaryMenuPublic.ExactCells
open OrdinaryPermissions DefinitionalCNF NativeRename
open scoped Classical
variable {X R:Type} [Fintype X] [CommRing R] (H:Geometry X) (G:CNF X) (eq_:incidences H.shape=incidences G)
private abbrev copies_:ℕ:=2*baseCopies H.k (batches_ H.shape)

def exposedLabels:ExactCells.Labels (H.printed (R:=R) G) (H.k+2) 64 H.copies_:=
  let T:=H.tensors (R:=R) G
  let B:=OrdinaryMenu.graph (h:=batches_ H.shape) H.owner H.row_ H.col_ T
  let E:=physical H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_ T
  let l:=globalRow H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_ T
  let c:=globalCol H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_ T
  (⟨E,l,c,labels_same H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_ T⟩:ExactCells.Labels B (H.k+2) 64 H.copies_).rename
    (H.iso_ G eq_)

def hiddenLabels:ExactCells.Labels (H.printed (R:=R) G) (H.k+2) 64 H.copies_:=
  (ExactCells.marked H.owner H.row_ H.col_ (H.tensors (R:=R) G) H.ports (by omega:0<H.k+2) H.fit_).rename (H.iso_ G eq_)

theorem exposed_wires_labeled:
    (H.exposed (R:=R) G eq_).rowWire=(seatChart (H.k+2) 64 H.copies_).trans (H.exposedLabels G eq_).wire ∧
    (H.exposed (R:=R) G eq_).colWire=(seatChart (H.k+2) 64 H.copies_).trans (H.exposedLabels G eq_).wire:=⟨rfl,rfl⟩

theorem hidden_wires_labeled:
    (H.hidden (R:=R) G eq_).rowWire=(seatChart (H.k+2) 64 H.copies_).trans (H.hiddenLabels G eq_).wire ∧
    (H.hidden (R:=R) G eq_).colWire=(seatChart (H.k+2) 64 H.copies_).trans (H.hiddenLabels G eq_).wire:=⟨rfl,rfl⟩

theorem full_cells (z:Cell (H.k+2) 64):
    OrdinaryMenuCells.count (H.exposedLabels (R:=R) G eq_).key z=Schedule.classHeight (records_ H.shape) (incidences_ H.shape) ∧
    OrdinaryMenuCells.count (H.hiddenLabels (R:=R) G eq_).key z=Schedule.classHeight (records_ H.shape) (incidences_ H.shape):=by
  have height_:height (H.k+2) H.copies_=Schedule.classHeight (records_ H.shape) (incidences_ H.shape):=by
    unfold Schedule.classHeight Schedule.b₀
    rw [H.active]
  exact ⟨((H.exposedLabels (R:=R) G eq_).count z).trans height_,((H.hiddenLabels (R:=R) G eq_).count z).trans height_⟩

theorem zero_both:(H.exposedLabels (R:=R) G eq_).score=0 ∧ (H.hiddenLabels (R:=R) G eq_).score=0:=
  ⟨(H.exposedLabels G eq_).zero,(H.hiddenLabels G eq_).zero⟩
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.exposed_wires_labeled
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.hidden_wires_labeled
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.full_cells
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.zero_both
