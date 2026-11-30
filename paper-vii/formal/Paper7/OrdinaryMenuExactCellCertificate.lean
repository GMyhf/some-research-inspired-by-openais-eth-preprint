import Paper7.OrdinaryMenuCellMass
import Paper7.OrdinaryMenuLinearNamedRoot
import Paper7.OrdinaryMenuDiagonalLiteralWires

/-! The original full-cell collision potential is zero on the actual
ordinary padding. Both endpoints of every counted real wire carry the
indicated labels. Transport uses the same physical row, column and wire
permutations as the packed graph. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.ExactCells
open SourceSeats SourceHost NativeNetwork NativePackets NativeRename OrdinaryMenuCells
open scoped Classical BigOperators
variable {R:Type} {a r b:ℕ} {N C:Net R}

structure Labels (N:Net R) (a r b:ℕ) where
  wire:Seat a r b≃N.E
  row:N.V→SourceSeats.Word a r
  col:N.W→SourceSeats.Word a r
  correct:∀z,(row (N.left (wire z)),col (N.right (wire z)))=cell z

namespace Labels
variable (H:Labels N a r b)
def key (w:N.E):Cell a r:=(H.row (N.left w),H.col (N.right w))
private theorem count_nat {E K:Type} [Fintype E] (f:E→K) (k:K):
    OrdinaryMenuCells.count f k=Nat.card {e:E//f e=k}:=Nat.card_eq_fintype_card.symm
private theorem seat_nat (c:Cell a r):Nat.card {z:Seat a r b//cell z=c}=SourceSeats.height a b:=by
  have h:=class_size (a:=a) (r:=r) (b:=b) c
  rwa [←Nat.card_eq_fintype_card] at h
theorem count (c:Cell a r):OrdinaryMenuCells.count H.key c=SourceSeats.height a b:=by
  let e:{z:Seat a r b//cell z=c}≃{w:N.E//H.key w=c}:=H.wire.subtypeEquiv (fun z=>by
    change cell z=c↔(H.row (N.left (H.wire z)),H.col (N.right (H.wire z)))=c
    rw [H.correct])
  exact (count_nat H.key c).trans ((Nat.card_congr e.symm).trans (seat_nat c))

include H in
theorem size:Fintype.card (Cell a r)*SourceSeats.height a b=Fintype.card N.E:=by
  have eq_:=Fintype.card_congr ((SourceSeats.chart a r b).symm.trans H.wire)
  simpa only [Fintype.card_prod,Fintype.card_fin,SourceSeats.height] using eq_

def score:ℤ:=∑c:Cell a r,((Fintype.card (Cell a r):ℤ)*OrdinaryMenuCells.count H.key c-Fintype.card N.E)^2

theorem zero:H.score=0:=by
  have scale:(Fintype.card (Cell a r):ℤ)*(SourceSeats.height a b:ℤ)=Fintype.card N.E:=by exact_mod_cast H.size
  simp only [score,H.count,scale,sub_self,zero_pow (by decide:2≠0),Finset.sum_const_zero]

theorem certified (delta:ℕ):OrdinaryMenuCells.full H.key delta:=by
  change H.score≤2*(Fintype.card N.E:ℤ)*(delta:ℤ)*(Fintype.card (Cell a r):ℤ)^2
  rw [H.zero]
  positivity

def rename (I:Iso N C):Labels C a r b where
  wire:=H.wire.trans I.edges
  row:=H.row∘I.rows.symm
  col:=H.col∘I.cols.symm
  correct:=by
    intro z
    change (H.row (I.rows.symm (C.left (I.edges (H.wire z)))),H.col (I.cols.symm (C.right (I.edges (H.wire z)))))=_
    rw [I.left,I.right,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact H.correct z
end Labels

variable [CommRing R] {X:Type} [Fintype X] [DecidableEq X] (s:Boundary.Scheduled.Source X) (G:DefinitionalCNF.CNF X)
  (eq_:OrdinaryPermissions.incidences s.F=OrdinaryPermissions.incidences G)

def boundary:Labels (s.physicalNet (R:=R) G) s.dim_ 64 s.copies_:=
  let T:=s.oldTables (R:=R) G
  (⟨s.numbering T,s.rowWord T,s.colWord T,s.labels T⟩:Labels (s.network T) s.dim_ 64 s.copies_).rename (s.originalIso G eq_)

section Marked
open SourceFilling
variable {m h:ℕ} {U V:Type} [Fintype U] [Fintype V] (own:U×Bool→V) (l:V→SourceSeats.Word m 64)
  (c:U→SourceSeats.Word m 64) (T:OrdinaryMenu.Tensors own R) (ord:Order U) (pos:0<m)
  (fit:∀u v,adjust (oldLoad own l c u v)≤height m (OrdinaryMenu.baselineQuarter m h))

def marked:Labels (OrdinaryMenu.graph (h:=h) own l c T) m 64 (2*OrdinaryMenu.baselineQuarter m h):=
  let B:=OrdinaryMenu.baseline (h:=h) own l c T
  let p:=halves (h:=h) pos
  let E:=base own l c fit ord
  let L:=OrdinaryMenuPublic.row own l c (height m (OrdinaryMenu.baselineQuarter m h))
  let C':=colWord own l c (height m (OrdinaryMenu.baselineQuarter m h))
  ⟨MarkedSeats.wire p B E,MarkedSeats.leftLabel B L,MarkedSeats.rightLabel B C',
    MarkedSeats.wire_cell p B E L C' (base_cell own l c fit ord)⟩
end Marked

def linear:Labels (LinearSource.net (R:=R) s G) s.dim_ 64 (2*OrdinaryMenu.baselineQuarter s.dim_ (LinearSource.blocks s)):=
  (marked (SourceFormula.sideOwner s.F) s.rows s.cols (s.oldTables G) s.ports s.active (LinearSource.quarter_fits s)).rename
    (OrdinaryMenuCore.Padded.LiteralPorts.actual s.F G s.rows s.cols (LinearSource.order s).name eq_)
end Paper7.OrdinaryMenuPublic.ExactCells
#print axioms Paper7.OrdinaryMenuPublic.ExactCells.Labels.count
#print axioms Paper7.OrdinaryMenuPublic.ExactCells.Labels.zero
#print axioms Paper7.OrdinaryMenuPublic.ExactCells.Labels.certified
#print axioms Paper7.OrdinaryMenuPublic.ExactCells.boundary
#print axioms Paper7.OrdinaryMenuPublic.ExactCells.linear
