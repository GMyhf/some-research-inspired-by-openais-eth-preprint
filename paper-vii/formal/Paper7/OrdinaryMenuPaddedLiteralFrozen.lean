import Paper7.OrdinaryMenuPaddedLiteralReads
import Paper7.OrdinaryMenuOrdinalFrozen

/-! Build a frozen root on the literal polynomial sign host itself.
Only the bijections of wire and vertex names are used to place its
ports. The old clause owner is the chosen original D label at the
actual retained coordinate. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.LiteralFrozen
open DefinitionalCNF CNFCloning OrdinaryPermissions SourceFormula SourceSeats
open NativeNetwork NativePackets NativeShadow NativeMesh OrdinaryMenuPublic LiteralPorts
open scoped Classical
variable {X A S : Type} [Fintype X] [CommRing A] [CommRing S] {a h k u : ℕ}
  (F : CNF X) (l : Nodes F→Word a 64) (c : Position F→Word a 64) (ports : OrdinaryMenuPublic.Order (Position F))
  (ha : 0<a) (fit : ∀v w,SourceFilling.adjust (SourceHost.oldLoad (sideOwner F) l c v w)
    ≤SourceSeats.height a (OrdinaryMenu.baselineQuarter a h)) (name : Fin k≃Additional (h:=h) F l c)
local notation "pol" => fixed F l c name
local notation "sg₀" => (fun _ : Position F=>false)
local notation "T₀" => (fun v x=>MvPolynomial.eval (fun i=>(NativeSigns.raw F i sg₀:ℤ))
  (NativeSigns.tables F v x))
local notation "e" => LiteralPorts.marked (R:=ℤ) F sg₀ l c name
local notation "seatMap" => NumberedRoot.wires_ (sideOwner F) l c T₀ ports ha fit
local notation "rword" => NumberedRoot.left_ (h:=h) (sideOwner F) l c T₀
local notation "cword" => NumberedRoot.right_ (h:=h) (sideOwner F) l c T₀
abbrev numbered := (seatMap).trans (e).edges
abbrev rowWord := rword ∘ (e).rows.symm
abbrev colWord := cword ∘ (e).cols.symm
local notation "rawNet" => NativeSigns.net (A:=A) (host F pol)
local notation "E₀" => numbered F l c ports ha fit name
local notation "L₀" => rowWord F l c name
local notation "C₀" => colWord F l c name

theorem labels (z : Seat a 64 (2*OrdinaryMenu.baselineQuarter a h)) :
    (L₀ ((rawNet).left (E₀ z)),C₀ ((rawNet).right (E₀ z)))=cell z := by
  change (rword ((e).rows.symm ((valued (R:=ℤ) (host F pol) (extend F pol sg₀)).left
      ((e).edges (seatMap z)))),
    cword ((e).cols.symm ((valued (R:=ℤ) (host F pol) (extend F pol sg₀)).right
      ((e).edges (seatMap z)))))=_
  rw [(e).left,(e).right,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact NumberedRoot.labels (sideOwner F) l c T₀ ports ha fit z

variable (hu : 0<u) (ua : u≤a) (room : u≤Observations.mass a h)
  (nodes : Points a u→Fin (Observations.mass a h*(2^(a+1)-1)+1)→S)
  (sep : ∀t,NativeProbes.Separated (nodes t))
def frozen : Frozen S rawNet :=
  SourceSeats.root rawNet E₀ L₀ C₀ (labels (A:=A) F l c ports ha fit name) ha hu ua room nodes sep
theorem old_clause (t : Points a u) (i : Fin F.length) :
    ((frozen (A:=A) F l c ports ha fit name hu ua room nodes sep).views t).rg
      (.inr (clause F pol i))=l (.inr i) ⟨_,t.property.2.trans_le ua⟩ := by
  change rword ((e).rows.symm (.inr (clause F pol i))) _=_
  rw [←marked_old_clause (R:=ℤ) F sg₀ l c name i,Equiv.symm_apply_apply]
  rfl
end Paper7.OrdinaryMenuCore.Padded.LiteralFrozen
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralFrozen.frozen
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralFrozen.old_clause
