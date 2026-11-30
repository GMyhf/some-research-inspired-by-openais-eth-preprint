import Paper7.OrdinaryMenuDeclaredDigits
import Paper7.OrdinaryMenuOrdinalReceiverRate
import Paper7.OrdinaryMenuLiteralObservations
import Paper7.OrdinaryMenuLiteralSignedSize
import Paper7.OrdinaryMenuProfileNumerators
import Paper7.OrdinaryMenuFreshOrder

/-! The packing, both signed files, and the size in the receiver's
quotient bound come from the same original chronological CNF numbering. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Observations
open SourceSeats SourceFormula CNFCloning HCSwitch PermanentEncoding
open DefinitionalCNF OrdinaryPermissions OrdinaryMenuPermission FinitePrecision
open OrdinaryMenuReceiver OrdinaryMenuThreshold.CountSchedule
open OrdinaryMenuCore.Padded
open scoped Classical

set_option maxHeartbeats 700000
attribute [local irreducible] receiverFormula NamedD.oldLabel NamedD.subdivisionLabel
  HCPermissions.immutable OrdinaryPermissions.bits
structure SourcePair (n K:ℕ) where
  root:Fin (N n)
  rep:Edge (Full n)→Fin K
  vars:Order (PermissionFileBounds.Name root K)
  ports:Order (Position (V:=PermissionFileBounds.Name root K) (receiverFormula (n:=n) (K:=K) root rep))

namespace SourcePair
variable {n K:ℕ} (p:SourcePair n K)
abbrev shape:=receiverFormula (n:=n) (K:=K) p.root p.rep
abbrev a:=dim p.shape
abbrev h:=OrdinaryMenuThreshold.CountSchedule.batches p.shape
abbrev row:=NamedD.oldLabel p.shape p.vars p.ports p.a
abbrev col:=NamedD.subdivisionLabel p.shape p.vars p.ports p.a
abbrev order:=completionOrder (h:=p.h) p.shape p.row p.col
abbrev flags:=OrdinaryMenuCore.Padded.fixed (a:=p.a) (r:=64) (h:=p.h) p.shape p.row p.col p.order.name
abbrev original (j:Bool):=OrdinaryMenuPermission.hard p.root p.rep (choice j)
abbrev source (j:Bool):=OrdinaryMenuCore.Padded.host (X:=PermissionFileBounds.Name p.root K) (k:=p.order.n)
  (p.original j) p.flags
abbrev amount (j:Bool):=size (X:=PermissionFileBounds.Name p.root K⊕Fin p.order.n) (p.source j)

private def emptySigns:HCPermissions.P (K:=K) (Full n)→Bool:=
  OrdinaryPermissions.bits (fun _ : Edge (Full n)=>true)
    (fun e j=>if j=p.rep e then GlobalParityHamiltonianPermission.gate (fun _ _=>false) e else true)
theorem degree (v:PermissionFileBounds.Name p.root K): occurrences p.shape v≤3:=by
  rw [shape,receiver_formula]
  exact OrdinaryMenuCore.Padded.core_degree p.root p.emptySigns v
theorem width:∀c∈p.shape,c.length≤3:=by
  rw [shape,receiver_formula]
  exact OrdinaryMenuCore.Padded.core_width p.root p.emptySigns
theorem same (j:Bool):incidences p.shape=incidences (p.original j):=by
  rw [shape,receiver_formula]
  exact OrdinaryMenuPermission.same p.root p.rep (fun _ _=>false) (choice j)

variable (active_:SourceSchedule.cutoff 3≤level p.shape)
def packing:ReceiverPacking p.a p.h p.root p.rep where
  row:=p.row
  col:=p.col
  names:=p.ports
  positive:=(active p.shape active_).1
  fit:=fits p.shape active_ p.vars p.ports p.degree p.width
include active_ in
theorem size_ratio (j:Bool):p.amount j≤2*mass p.a p.h:=
  (signed_size (p.same j) p.flags p.flags).le.trans
    (physical_ratio p.shape p.vars p.ports active_ p.degree p.width p.order.name)

include active_ in
theorem positive_price:0<mass p.a p.h/(16*64):=by
  obtain ⟨positive,scale⟩:=active p.shape active_
  have live:0<p.a:=positive
  have room:15*p.a+4≤level p.shape:=scale
  have power:(2:ℕ)^10≤2^(level p.shape-2):=Nat.pow_le_pow_right (by decide) (by omega)
  have wire:mass p.a p.h=3*2^(level p.shape-2):=
    OrdinaryMenu.printed_wires (level p.shape) p.a scale positive
  rw [wire]
  apply Nat.div_pos _ (by decide)
  norm_num at power ⊢
  omega

variable {P I:Type} (A:P→Type) [∀z,CommRing (A z)]
  (q:I→(z:P)×Read p.a p.h (A z)) (base:∀z,TruncatedProbeMenu.Base→+*A z)
abbrev data (i:I) (j:Bool):FinitePrecision.Word (q i).2.width:=
  Observations.words p.root p.rep (p.packing active_) A q i j

abbrev literalWord (i:I) (j:Bool):FinitePrecision.Word (q i).2.width:=
  (q i).2.coordinate (OrdinaryMenuCore.Padded.LiteralMenu.value p.shape (p.original j) (p.same j)
    p.row p.col p.ports (p.packing active_).positive (p.packing active_).fit p.order.name (q i).2.item)

private theorem original_table (R:Type) [CommRing R] (j:Bool):
    receiverTables (n:=n) (K:=K) p.root p.rep R j=
      OrdinaryMenuPermission.signed (A:=R) p.shape (p.original j):=by
  unfold receiverTables binaryTensors permission shape original receiverFormula
  rfl
attribute [local irreducible] Observations.value OrdinaryMenuCore.Padded.LiteralMenu.value

theorem literal_word (i:I) (j:Bool):p.literalWord active_ A q i j=p.data active_ A q i j:=by
  unfold literalWord data Observations.words PhysicalPair.words
  change _ = (q i).2.coordinate (Observations.value (receiverOwner (n:=n) (K:=K) p.root p.rep)
    p.row p.col p.ports (p.packing active_).positive (p.packing active_).fit
    (receiverTables (n:=n) (K:=K) p.root p.rep (A (q i).1) j) (q i).2.item)
  rw [p.original_table (A (q i).1) j]
  exact congrArg (q i).2.coordinate (OrdinaryMenuCore.Padded.LiteralMenu.value_eq p.shape (p.original j) (p.same j)
    p.row p.col p.ports (p.packing active_).positive (p.packing active_).fit p.order.name (q i).2.item)

include base in
theorem forced [Fintype I] [DecidableEq I] {d u C:ℕ} {paths:List (List ℕ)}
    {out:Box (fun i=>2^(q i).2.width)→FinitePrecision.Word u}
    (gate:ProfileGate (fun i=>2^(q i).2.width) paths u out) (one:1≤u)
    (correct:∀j:Bool,narrow one (out (fun i=>asPoint (p.literalWord active_ A q i j)))=
      ((bit p.root p.rep j).toNat:FinitePrecision.Word 1))
    (dep:0<d) (height:∀s∈paths,s.length≤d)
    (j:Bool) (shallow:d≤C*Nat.clog 2 (Nat.clog 2 (p.amount j))):
    ∃s∈paths,mass p.a p.h/(16*64)≤depthOfSchedule s ∧
      ∃e∈s,2^(p.amount j/(2*(16*64)*(C*Nat.clog 2 (Nat.clog 2 (p.amount j)))))-1≤e:=
  Observations.numerator p.root p.rep (p.packing active_) A q base gate one
    (by simpa only [p.literal_word] using correct) (p.positive_price active_) dep height
    (p.size_ratio active_ j) shallow

include base in
theorem numerator_bits [Fintype I] [DecidableEq I] {d u C:ℕ} {r:QuotientNumerators.Prices}
    {out:Box (fun i=>2^(q i).2.width)→FinitePrecision.Word u}
    (gate:QuotientNumerators.Recorded (fun i=>2^(q i).2.width) r u out) (one:1≤u)
    (correct:∀j:Bool,narrow one (out (fun i=>asPoint (p.literalWord active_ A q i j)))=
      ((bit p.root p.rep j).toNat:FinitePrecision.Word 1))
    (dep:0<d) (height:∀s∈QuotientNumerators.exponents r,s.length≤d)
    (j:Bool) (shallow:d≤C*Nat.clog 2 (Nat.clog 2 (p.amount j))):
    ∃s∈r,mass p.a p.h/(16*64)≤depthOfSchedule (s.map Prod.fst) ∧
      ∃e∈s,2^(p.amount j/(2*(16*64)*(C*Nat.clog 2 (Nat.clog 2 (p.amount j)))))-1≤e.1 ∧ e.1+u≤e.2:=
  QuotientNumerators.real_width gate (p.forced active_ A q base (QuotientNumerators.plain gate)
    one correct dep height j shallow)
end SourcePair
end Paper7.OrdinaryMenuPublic.Observations
#print axioms Paper7.OrdinaryMenuPublic.Observations.SourcePair.packing
#print axioms Paper7.OrdinaryMenuPublic.Observations.SourcePair.size_ratio
#print axioms Paper7.OrdinaryMenuPublic.Observations.SourcePair.forced
#print axioms Paper7.OrdinaryMenuPublic.Observations.SourcePair.numerator_bits
