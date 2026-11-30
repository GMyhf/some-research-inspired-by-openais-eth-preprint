import Paper7.OrdinaryMenuBoundaryNamedCNF
import Paper7.OrdinaryMenuCoordinates
import Paper7.OrdinaryMenuFair

/-! The positive public layout supplies one common indexed input array
over every literal-sign choice. Each entry is an actual selected return,
mode sum, complete probe or interpolation coefficient. The first
distinguishing observation pays along a real trace of this receiver. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
open SourceSeats DefinitionalCNF OrdinaryPermissions FinitePrecision OrdinaryMenuReceiver ModeLabels
open scoped Classical BigOperators
variable {X:Type} [Fintype X] [DecidableEq X] (s:Source X)
abbrev SignsFile:={G:CNF X//incidences s.F=incidences G}
abbrev childPower:=SourceSchedule.physical s.level_/(4*64^2*2^s.dim_)
abbrev probePower:=SourceSchedule.physical s.level_/(4*2^s.dim_)
abbrev mode_ (i:Fin s.dim_) (b:ℕ):=SelectedRows.Address (symbols (r:=64) (b:=s.copies_) i) i.val b

inductive Target (R:Type) [CommRing R] : (s.SignsFile→R)→ℕ→Prop
  | group (i:Fin s.dim_) (t:FinitePrecision.Word (s.dim_+1)) (live:Active i.val t) (z:R)
      {k:ℕ} (β:s.mode_ i k) (g:Fin 64):Target R (fun x=>s.actualChild x.val x.property i t z β g) s.childPower
  | products (i:Fin s.dim_) (t:FinitePrecision.Word (s.dim_+1)) (live:Active i.val t) (z:R)
      {k e:ℕ} (β:Fin e→s.mode_ i k) (terms:Finset (Fin e)) (gs:Finset (Fin 64)) (present:gs.Nonempty):
      Target R (fun x=>∑j∈terms,∏g∈gs,s.actualChild x.val x.property i t z (β j) g) (gs.card*s.childPower)
  | complete (i:Fin s.dim_) (t:FinitePrecision.Word (s.dim_+1)) (live:Active i.val t) (z:R)
      {k e:ℕ} (β:Fin e→s.mode_ i k) (terms:Finset (Fin e)):
      Target R (fun x=>∑j∈terms,∏g,s.actualChild x.val x.property i t z (β j) g) s.probePower
  | whole (i:Fin s.dim_) (t:FinitePrecision.Word (s.dim_+1)) (live:Active i.val t) (z:R):
      Target R (fun x=>s.actualProbe x.val x.property t z) s.probePower
  | jet (i:Fin s.dim_) (t:FinitePrecision.Word (s.dim_+1)) (live:Active i.val t)
      {m w:ℕ} (nodes:Fin m→R) (j:Fin w):Target R
        (fun x=>NativeProbes.retain nodes (fun k=>s.actualProbe x.val x.property t (nodes k)) w j) s.probePower

variable {R:Type} [CommRing R] (φ:TruncatedProbeMenu.Base→+*R)
include φ in
theorem Target.divides {v:s.SignsFile→R} {b:ℕ} (q:s.Target R v b) (x:s.SignsFile):(2:R)^b∣v x:=by
  cases q with
  | group i t live z β g=>exact s.physical_group x.val x.property φ i t live z β g
  | products i t live z β terms gs _=>exact s.product_prefix x.val x.property φ i t live z β terms gs
  | complete i t live z β terms=>exact s.complete_modes x.val x.property φ i t live z β terms
  | whole i t live z=>exact s.physical_probe x.val x.property φ i t live z
  | jet i t live nodes j=>exact s.physical_jet x.val x.property φ i t live nodes j
theorem Target.price {v:s.SignsFile→R} {b:ℕ} (q:s.Target R v b):s.childPower≤b:=by
  have upper:s.childPower≤s.probePower:=Nat.div_le_div_left (Nat.mul_le_mul_right _ (by decide:4≤4*64^2))
    (by positivity:0<4*2^s.dim_)
  cases q with
  | group=>rfl
  | products _ _ _ _ _ _ _ present=>exact Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr present)
  | complete | whole | jet=>exact upper
structure Read (R:Type) [CommRing R] where
  value:s.SignsFile→R
  price:ℕ
  actual:s.Target R value price
  width:ℕ
  coordinate:R→+FinitePrecision.Word width
abbrev Read.cap (q:s.Read R):=min q.width q.price
abbrev Read.low (q:s.Read R) (x:s.SignsFile):FinitePrecision.Word (Read.cap s q):=
  narrow (min_le_left _ _) (q.coordinate (q.value x))
include φ in
theorem common_low (q:s.Read R) (x:s.SignsFile):Read.low s q x=0:=
  coordinate_zero q.coordinate _ (Target.divides s φ q.actual x) (min_le_left _ _) (min_le_right _ _)

variable {P I:Type} (A:P→Type) [∀p,CommRing (A p)] (base:∀p,TruncatedProbeMenu.Base→+*A p)
  (q:I→(p:P)×s.Read (A p)) (pair_:Bool→s.SignsFile)
abbrev words (i:I) (b:Bool):FinitePrecision.Word (q i).2.width:=(q i).2.coordinate ((q i).2.value (pair_ b))
include base in
theorem word_agreement (i:I):AgreeAt s.childPower (words s A q pair_ i):=by
  let h:=coordinate_agree (q i).2.coordinate (fun b=>(q i).2.value (pair_ b))
    (fun b=>Target.divides s (base _) (q i).2.actual (pair_ b))
  exact fun k fit small=>h k fit (small.trans (Target.price s (q i).2.actual))
include base in
theorem charged {K:Type} {cap:ℕ} (D:Receiver (fun i=>(q i).2.width) (words s A q pair_) K cap)
    {start tr v tr' w} (r:D.Run false start tr v) (u:D.Run true start tr' w) (different:v≠w):
    ∃x∈tr,∃a∈(D.view x).paths,s.childPower<(D.view x).k+a.sum ∧ s.childPower+1-cap≤a.sum:=
  D.charged r u different s.childPower (word_agreement s A base q pair_)
end Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.common_low
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.charged
