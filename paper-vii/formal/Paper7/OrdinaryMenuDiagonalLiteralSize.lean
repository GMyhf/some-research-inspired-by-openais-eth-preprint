import Paper7.OrdinaryMenuDiagonalOriginal
import Paper7.OrdinaryMenuPaddedLiteralReads
import Paper7.OrdinaryMenuCountSchedule

/-! The quadratic schedule is the size of the literal padded CNF on
which both layouts are placed. Each declared old variable and clause
and each appended fixed unit is counted at its original ordinal. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal
open NativeNetwork NativePackets SourceSeats SourceFormula CNFCloning DefinitionalCNF OrdinaryPermissions
open OrdinaryMenuCore.Padded OrdinaryMenuPublic OrdinaryMenuThreshold.CountSchedule
open scoped Classical
variable {X:Type} [Fintype X] (F:CNF X)
def records_:=Fintype.card (Nodes F)
def incidences_:=Fintype.card (Position F)
theorem old_size:records_ F=size F:=by simp [records_,Nodes,size]
variable (k:ℕ) (active:Schedule.dim (records_ F) (incidences_ F)=k+2)
abbrev labels:=oldL (V:=Nodes F) k
abbrev columns:=oldC (E:=Position F) k
abbrev batches_:=Schedule.q (records_ F) (incidences_ F)
variable {j:ℕ} (name:Fin j≃Additional (h:=batches_ F) F (labels F k) (columns F k))
abbrev signs_:=fixed (a:=k+2) (r:=64) (h:=batches_ F) F (labels F k) (columns F k) name
abbrev file:=host F (signs_ F k name)
include active in
theorem literal_size:size (file F k name)=PermissionUniversalSchedule.padded
    (Schedule.lam (records_ F) (incidences_ F)) (records_ F) (incidences_ F):=by
  let T:OrdinaryMenu.Tensors (sideOwner F) ℤ:=fun _ _=>0
  have measured:=literal_wires F (labels F k) (columns F k) T name (packed (sideOwner F) (records_ F) k active T)
  have mass_:=exact_size (sideOwner F) (records_ F) k active T
  rw [mass_,literal_count] at measured
  have ports_:incidences_ F=lengthSum F:=PhysicalCells.positions F
  rw [old_size F]
  change Fintype.card (X⊕Fin j)+(file F k name).length=_
  unfold file
  rw [Fintype.card_sum,Fintype.card_fin,OrdinaryMenuCore.Padded.rows]
  change _=3*2^(2*Nat.clog 2 (64*(size F+2*incidences_ F+2))-2)+size F-2*incidences_ F
  rw [old_size F] at measured
  change 2*(lengthSum F+j)=3*2^(2*Nat.clog 2 (64*(size F+2*incidences_ F+2))-2) at measured
  unfold size at measured ⊢
  omega
include active in
theorem printed_bounds:
    let lam:=Schedule.lam (records_ F) (incidences_ F)
    let sz:=size (file F k name)
    2^(lam-1)<sz ∧ sz≤2^lam ∧ Nat.clog 2 sz=lam ∧
      k+2+1=2*(Nat.clog 2 sz/131072)+1 ∧
      PermissionUniversalSchedule.mass lam≤3*128^2*(records_ F+2*incidences_ F+2)^2:=by
  dsimp only
  rw [literal_size F k active name]
  let s:=records_ F
  let h:=incidences_ F
  have limits:=Schedule.exact_padded s h
  exact ⟨limits.1,limits.2.1,limits.2.2,by rw [←active];exact (Schedule.actual_window s h).1,Schedule.square s h⟩
end Paper7.OrdinaryMenuDiagonal.Literal
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.literal_size
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.printed_bounds
