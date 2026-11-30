import Paper7.OrdinaryMenuBoxOriginal
import Paper7.OrdinaryMenuFair

/-! Apply both path theorems to the actual empty and directed-cycle
permission files on the very same signed-clause graph and marker placement. -/
noncomputable section
namespace Paper7.OrdinaryMenuPermission
open NativeNetwork SourceSeats SourceHost SourceFormula SourceFilling FinitePrecision OrdinaryMenuReceiver
open CNFCloning PermanentEncoding HCSwitch HCPermissions
open scoped Classical
variable {n K:ℕ} (root:Fin (N n)) (rep:Edge (Full n)→Fin K)
def bit (b:Bool):Bool:=(Nat.card (OrdinaryPermissions.model (hard root rep (choice b)))).testBit 0
theorem bit_eq (b:Bool):bit root rep b=b:=by
  cases b
  · change (Nat.card (OrdinaryPermissions.model (hard root rep (fun _ _=>false)))).testBit 0=false
    rw [empty];decide
  · change (Nat.card (OrdinaryPermissions.model (hard root rep (successor n)))).testBit 0=true
    rw [unique];decide
def binaryTensors (A:Type) [CommRing A]:Bool→OrdinaryMenu.Tensors (sideOwner (fixed root rep)) A:=
  fun b=>permission (A:=A) root rep (choice b)
attribute [local irreducible] permission binaryTensors HCPermissions.immutable
variable {a r h:ℕ} {R:Type} [CommRing R] (φ:TruncatedProbeMenu.Base→+*R)
  (l:Nodes (fixed root rep)→SourceSeats.Word a r) (c:Position (fixed root rep)→SourceSeats.Word a r) (ha:0<a)
  (fit:∀u v,adjust (oldLoad (sideOwner (fixed root rep)) l c u v)≤height a (OrdinaryMenu.baselineQuarter a h))
local notation "B" => mass_ (a:=a) (r:=r) (h:=h)/(16*r)
variable {I:Type} {w:I→ℕ} {v:(i:I)→Bool→FinitePrecision.Word (w i)} {b:I→ℕ}
  (real:∀i,Coordinate (sideOwner (fixed root rep)) l c (binaryTensors root rep R) ha fit (w i) (v i) (b i)) (pr:0<r)
include real pr φ in
theorem path {S:Type} {cap:ℕ} (D:Receiver w v S cap) {start tr next_ out ans}
    (r₀:D.Run false start tr out) (r₁:D.Run true start next_ ans)
    (right₀:out=bit root rep false) (right₁:ans=bit root rep true):
    ∃s∈tr,∃p∈(D.view s).paths,B<(D.view s).k+p.sum ∧ B+1-cap≤p.sum:=by
  apply original_path φ real D pr r₀ r₁ _ B (fun i=>(real i).base_floor pr)
  rw [right₀,right₁,bit_eq,bit_eq];decide
include real pr φ in
theorem gate_box [Fintype I] [DecidableEq I] {u d:ℕ} {ps:List (List ℕ)} {out:Box (fun i=>2^(w i))→FinitePrecision.Word u}
    (g:ProfileGate (fun i=>2^(w i)) ps u out) (one:1≤u)
    (right:∀j:Bool,narrow one (out (fun i=>asPoint (v i j)))=((bit root rep j).toNat:FinitePrecision.Word 1))
    (pos:0<B) (dep:0<d) (limit:∀s∈ps,s.length≤d):
    ∃s∈ps,B≤depthOfSchedule s ∧ ∃x∈s,2^(B/d+(if B%d=0 then 0 else 1))-1≤x:=by
  apply menu_box φ real g one _ pr (fun i=>(real i).base_floor pr) pos dep limit
  rw [right,right,bit_eq,bit_eq];decide
end Paper7.OrdinaryMenuPermission
#print axioms Paper7.OrdinaryMenuPermission.path
#print axioms Paper7.OrdinaryMenuPermission.gate_box
