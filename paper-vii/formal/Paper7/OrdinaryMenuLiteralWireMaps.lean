import Paper7.OrdinaryMenuPaddedLiteralReads
import Paper7.OrdinaryMenuDiagonalOriginal
import Paper7.OrdinaryMenuPublicChart

/-! Data-only permutations for the printed CNF and for each of the two
packing charts. None of the three permutations takes a sign input or a
coefficient table. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.LiteralPorts
open DefinitionalCNF CNFCloning SourceFormula OrdinaryPermissions SourceSeats NativeRename
variable {X R:Type} [Fintype X] [CommRing R] {h a r k:ℕ}
  (S F:CNF X) (l:Nodes S→Word a r) (c:Position S→Word a r)
  (nm:Fin k≃Additional (h:=h) S l c)
def dataEdges:=(endpoints nm (Position S×Bool)).symm.trans (halfWires S (fixed S l c nm))
theorem actual_edges (eq_:incidences S=incidences F):(actual (R:=R) S F l c nm eq_).edges=dataEdges S l c nm:=rfl
end Paper7.OrdinaryMenuCore.Padded.LiteralPorts
namespace Paper7.OrdinaryMenuDiagonal
open SourceSeats ExposureSeats ModeLabels NativeNetwork NativePackets NativeRename
variable {k r q:ℕ} {E V R:Type} [Fintype E] [Fintype V] [CommRing R]
  (own:E×Bool→V) (l:V→SourceSeats.Word (k+2) r) (c:E→SourceSeats.Word (k+2) r)
  (fit:∀u v,SourceFilling.adjust (SourceHost.oldLoad own l c u v)≤height (k+2) (baseCopies k q))
  (word:SourceSeats.Word (k+2) r) (slots:E↪Segment k r (2*baseCopies k q))
  (diagonal:∀e,cell (seat (slots e) 0)=(word,word)) (T:OrdinaryMenu.Tensors own R)
def exposedMap:=((seatChart (k+2) r (2*baseCopies k q)).trans
    ((reverseSeat (k+2) r (2*baseCopies k q)).trans (positions slots (core word slots diagonal)).symm)).trans
      (endpoints (old_units own l c fit word slots diagonal) (E×Bool))
theorem exposed_row_map:(samePack own l c fit word slots diagonal T).rowWire=exposedMap own l c fit word slots diagonal:=rfl
theorem exposed_col_map:(samePack own l c fit word slots diagonal T).colWire=exposedMap own l c fit word slots diagonal:=rfl
end Paper7.OrdinaryMenuDiagonal
namespace Paper7.OrdinaryMenuPublic
open SourceSeats SourceFilling SourceHost NativeNetwork NativePackets
variable {a h:ℕ} {E V R:Type} [Fintype E] [Fintype V] [CommRing R]
  (own:E×Bool→V) (l:V→Word a 64) (c:E→Word a 64) (names:Order E) (ha:0<a)
  (fit:∀u v,adjust (oldLoad own l c u v)≤SourceSeats.height a (OrdinaryMenu.baselineQuarter a h))
  (T:OrdinaryMenu.Tensors own R)
def maskedMap:=(seatChart a 64 (2*OrdinaryMenu.baselineQuarter a h)).trans
  ((MarkedSeats.splitSeats (halves (h:=h) ha)).trans (Equiv.sumCongr (base own l c fit names) MarkedSeats.portEquiv))
theorem masked_row_map:(packed own l c T names ha fit).rowWire=maskedMap own l c names ha fit:=rfl
theorem masked_col_map:(packed own l c T names ha fit).colWire=maskedMap own l c names ha fit:=rfl
end Paper7.OrdinaryMenuPublic
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.actual_edges
#print axioms Paper7.OrdinaryMenuDiagonal.exposed_row_map
#print axioms Paper7.OrdinaryMenuPublic.masked_row_map
