import Paper7.OrdinaryMenuOrdinalReceiver
import Paper7.OrdinaryMenuMinimum
import Paper7.OrdinaryMenuCountPhysicalSize

/-! The independent-box inequality is expressed in the actual number
of variables plus clauses. The sharp true-menu quotient subtracts the
coordinate on the public first instance and is exact on both inputs. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.CountSchedule
open SourceSeats SourceFormula OrdinaryMenuPublic DefinitionalCNF CNFCloning OrdinaryPermissions OrdinaryMenuCore.Padded
variable {X:Type} [Fintype X] [DecidableEq X] (F:CNF X)
  (vars:Order X) (ports:Order (Position F)) (big:SourceSchedule.cutoff 3≤level F)
  (deg:∀v,occurrences F v≤3) (wid:∀c∈F,c.length≤3)
local notation "row₀" => NamedD.oldLabel F vars ports (dim F)
local notation "col₀" => NamedD.subdivisionLabel F vars ports (dim F)
include big deg wid in
theorem physical_ratio {k:ℕ} (name:Fin k≃OrdinaryMenuCore.Padded.Additional (h:=batches F) F row₀ col₀):
    size (X:=X⊕Fin k) (OrdinaryMenuCore.Padded.host (X:=X) (k:=k) F
      (OrdinaryMenuCore.Padded.fixed (a:=dim F) (r:=64) (h:=batches F) F row₀ col₀ name))≤
      2*Observations.mass (dim F) (batches F):=by
  rw [actual_size F vars ports big deg wid name]
  have wire:Observations.mass (dim F) (batches F)=3*2^(level F-2):=
    OrdinaryMenu.printed_wires (level F) (dim F) (active F big).2 (active F big).1
  have volume_:=SourceSchedule.volume (size F) (Fintype.card (Position F×Bool))
  change 48*(size F+Fintype.card (Position F×Bool)+2)≤3*2^(level F-2) at volume_
  unfold addedSize PermissionUniversalSchedule.padded PermissionUniversalSchedule.mass
  rw [wire];omega
end Paper7.OrdinaryMenuThreshold.CountSchedule

namespace Paper7.OrdinaryMenuPublic.Observations
open SourceSeats OrdinaryMenuPermission OrdinaryMenuReceiver HCSwitch PermanentEncoding FinitePrecision
variable {a h n K:ℕ} (root:Fin (N n)) (rep:Edge (Full n)→Fin K)
  (G:ReceiverPacking (n:=n) (K:=K) a h root rep)
  {P I:Type} (A:P→Type) [∀p,CommRing (A p)] (q:I→(p:P)×Read a h (A p))
local notation "menu₀" => words root rep G A q
attribute [local irreducible] receiverFormula receiverTables receiverOwner Observations.value PhysicalPair.words words
theorem sharp (different:∃i,menu₀ i false≠menu₀ i true):
    let m:=minimum (fun i=>(q i).2.width) menu₀ different
    (∀i,AgreeAt m (menu₀ i)) ∧ ∃i,m<(q i).2.width ∧
      (∀z∈[menu₀ i false,menu₀ i true],2^m∣(z-menu₀ i false).val) ∧
        ((↑((menu₀ i false-menu₀ i false).val/2^m):FinitePrecision.Word 1)=0 ∧
         (↑((menu₀ i true-menu₀ i false).val/2^m):FinitePrecision.Word 1)=1):=
  sharp_minimum _ _ different

variable (base:∀p,TruncatedProbeMenu.Base→+*A p)
include base in
theorem numerator [Fintype I] [DecidableEq I] {d u C size_:ℕ} {paths:List (List ℕ)}
    {out:Box (fun i=>2^(q i).2.width)→FinitePrecision.Word u}
    (gate:ProfileGate (fun i=>2^(q i).2.width) paths u out) (one:1≤u)
    (correct:∀j:Bool,narrow one (out (fun i=>asPoint (menu₀ i j)))=((bit root rep j).toNat:FinitePrecision.Word 1))
    (pos:0<mass a h/(16*64)) (dep:0<d) (height:∀p∈paths,p.length≤d)
    (size_bound:size_≤2*mass a h) (shallow:d≤C*Nat.clog 2 (Nat.clog 2 size_)):
    ∃path∈paths,mass a h/(16*64)≤depthOfSchedule path ∧
      ∃exponent∈path,2^(size_/(2*(16*64)*(C*Nat.clog 2 (Nat.clog 2 size_))))-1≤exponent:=by
  obtain ⟨p,hp,forced,j,hj,peak⟩:=box root rep G A q base (floor A q) gate one correct pos dep height
  exact ⟨p,hp,forced,j,hj,explicit_rate (by decide:0<2) dep size_bound shallow peak⟩
end Paper7.OrdinaryMenuPublic.Observations
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.physical_ratio
#print axioms Paper7.OrdinaryMenuPublic.Observations.sharp
#print axioms Paper7.OrdinaryMenuPublic.Observations.numerator
