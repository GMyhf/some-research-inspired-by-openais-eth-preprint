import Paper7.OrdinaryMenuOrdinalPair
import Paper7.OrdinaryMenuPermissionReceiver
import Paper7.AlgebraPermissionFileBounds

/-! Both quotient-legality models on the actual graph-only ordinal
packing. A single observer may combine inputs from different native
precision rings, in any order and with repeated uses. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Observations
open SourceSeats SourceHost SourceFilling SourceFormula CNFCloning NativeNetwork FinitePrecision
open OrdinaryMenuPermission OrdinaryMenuReceiver HCSwitch PermanentEncoding MeasureTheory
open scoped Classical
set_option maxHeartbeats 450000
attribute [local irreducible] binaryTensors permission HCPermissions.immutable
variable {a h n K : ℕ} (root : Fin (N n)) (rep : Edge (Full n)→Fin K)
def receiverFormula : DefinitionalCNF.CNF (PermissionFileBounds.Name root K) :=
  OrdinaryMenuPermission.fixed (n:=n) (K:=K) root rep
def receiverOwner : Position (receiverFormula (n:=n) (K:=K) root rep)×Bool→Nodes (receiverFormula (n:=n) (K:=K) root rep) :=
  sideOwner (receiverFormula (n:=n) (K:=K) root rep)
def receiverTables (B : Type) [CommRing B] : Bool→OrdinaryMenu.Tensors (receiverOwner (n:=n) (K:=K) root rep) B :=
  binaryTensors (n:=n) (K:=K) root rep B
theorem receiver_formula : receiverFormula root rep=OrdinaryMenuPermission.fixed (n:=n) (K:=K) root rep := rfl
theorem receiver_tables (B : Type) [CommRing B] : receiverTables root rep B=binaryTensors (n:=n) (K:=K) root rep B :=
  rfl
#print axioms receiverFormula
#print axioms receiverOwner
#print axioms receiverTables
attribute [local irreducible] receiverFormula receiverTables receiverOwner Observations.value PhysicalPair.words
structure ReceiverPacking {n K : ℕ} (a h : ℕ) (root : Fin (N n)) (rep : Edge (Full n)→Fin K) where
  row : Nodes (receiverFormula (n:=n) (K:=K) root rep)→SourceSeats.Word a 64
  col : Position (receiverFormula (n:=n) (K:=K) root rep)→SourceSeats.Word a 64
  names : Order (Position (receiverFormula (n:=n) (K:=K) root rep))
  positive : 0<a
  fit : ∀u v:SourceSeats.Word a 64,adjust (oldLoad (receiverOwner (n:=n) (K:=K) root rep) row col u v)≤
    height a (OrdinaryMenu.baselineQuarter a h)
variable (G : ReceiverPacking (n:=n) (K:=K) a h root rep)
variable {P I : Type} (A : P→Type) [∀p,CommRing (A p)] (q : I→(p:P)×Read a h (A p))
local notation "S₀" => receiverFormula (n:=n) (K:=K) root rep
local notation "own" => receiverOwner (n:=n) (K:=K) root rep
local notation "T" => fun p:P=>receiverTables (n:=n) (K:=K) root rep (A p)
def words (i : I) (b : Bool) : FinitePrecision.Word (q i).2.width :=
  PhysicalPair.words (P:=P) (I:=I) (U:=Position S₀) (V:=Nodes S₀) (a:=a) (h:=h)
    own G.row G.col G.names G.positive G.fit A T q i b
#print axioms words

variable (base : ∀p,TruncatedProbeMenu.Base→+*A p)
local notation "W₀" => words root rep G A q
include base in
theorem agree (i : I) : AgreeAt (power (q i).2.item) (W₀ i) :=
  PhysicalPair.agree (U:=Position S₀) (V:=Nodes S₀) own G.row G.col G.names G.positive G.fit A T q base i

theorem floor (i : I) : mass a h/(16*64)≤power (q i).2.item := PhysicalPair.floor A q i

variable {b : ℕ} (paid : ∀i,b≤power (q i).2.item)
include base paid in
theorem path {State : Type} {cap : ℕ} (D : Receiver (fun i=>(q i).2.width) W₀ State cap)
    {start t₀ t₁ out answer} (left : D.Run false start t₀ out) (right : D.Run true start t₁ answer)
    (correct₀ : out=bit root rep false) (correct₁ : answer=bit root rep true) :
    ∃s∈t₀,∃p∈(D.view s).paths,b<(D.view s).k+p.sum ∧ b+1-cap≤p.sum := by
  apply PhysicalPair.path (U:=Position S₀) (V:=Nodes S₀) own G.row G.col G.names G.positive G.fit A T q base paid D left right
  rw [correct₀,correct₁,bit_eq,bit_eq];decide

include base paid in
theorem box [Fintype I] [DecidableEq I] {u d : ℕ} {ps : List (List ℕ)}
    {out : Box (fun i=>2^(q i).2.width)→FinitePrecision.Word u}
    (gate : ProfileGate (fun i=>2^(q i).2.width) ps u out) (one : 1≤u)
    (correct : ∀j:Bool,narrow one (out (fun i=>asPoint (W₀ i j)))=((bit root rep j).toNat:FinitePrecision.Word 1))
    (pos : 0<b) (dep : 0<d) (limit : ∀s∈ps,s.length≤d) :
    ∃s∈ps,b≤depthOfSchedule s ∧ ∃v∈s,2^(b/d+(if b%d=0 then 0 else 1))-1≤v := by
  apply PhysicalPair.box (U:=Position S₀) (V:=Nodes S₀) own G.row G.col G.names G.positive G.fit A T q base paid gate one _ pos dep limit
  change narrow one (out (fun i=>asPoint (W₀ i false)))≠narrow one (out (fun i=>asPoint (W₀ i true)))
  rw [correct,correct,bit_eq,bit_eq];decide

include base paid in
theorem fair {State Ω : Type} {cap : ℕ} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω→Receiver (fun i=>(q i).2.width) W₀ State cap) (start : Ω→State)
    (result : Ω→Bool→Bool) (tr : Ω→Bool→List State)
    (run_ : ∀x e,(D x).Run e (start x) (tr x e) (result x e))
    (limited : ∀x s,s∈tr x false→((D x).view s).k+((D x).view s).loss≤b) :
    (∫x,(correct (result x false) (bit root rep false)+correct (result x true) (bit root rep true))/2 ∂μ)=1/2 := by
  simp only [bit_eq]
  exact PhysicalPair.fair (U:=Position S₀) (V:=Nodes S₀) own G.row G.col G.names G.positive G.fit A T q base paid
    μ D start result tr run_ limited

end Paper7.OrdinaryMenuPublic.Observations
#print axioms Paper7.OrdinaryMenuPublic.Observations.path
#print axioms Paper7.OrdinaryMenuPublic.Observations.box
#print axioms Paper7.OrdinaryMenuPublic.Observations.fair
