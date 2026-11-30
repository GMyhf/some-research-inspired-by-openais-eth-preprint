import Paper7.OrdinaryMenuLinearLiteralReceiver
import Paper7.OrdinaryMenuBoundaryLiteralFair

/-! The receiver over whole values can use the stronger precision at
which completed products, mode sums, probes and jets agree. The typed
menu specifies which of its entries are complete. This restriction
charges the real loss on a dependency path for both source packings. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Observations
open OrdinaryMenuReceiver OrdinaryMenuThreshold.CountSchedule OrdinaryMenuPermission FinitePrecision
open scoped Classical
variable {a h:ℕ} {R:Type}

def Item.Whole:Item a h R→Prop
  | .group .. => False
  | .products _ _ _ _ _ _ gs _=>gs=Finset.univ
  | .probe .. | .jet ..=>True

theorem Item.whole_price (z:Item a h R) (active:0<a) (done_:z.Whole):power z=mass a h/16:=by
  cases z with
  | group=>exact done_.elim
  | products _ _ _ _ _ _ gs _=>
    change gs=Finset.univ at done_
    change gs.card*(mass a h/(16*64))=mass a h/16
    rw [done_,Finset.card_univ,Fintype.card_fin]
    exact full_groups a h active
  | probe | jet=>rfl

namespace SourcePair
variable {n K:ℕ} (p:SourcePair n K) (active_:SourceSchedule.cutoff 3≤level p.shape)
  {P I:Type} (A:P→Type) [∀z,CommRing (A z)] (q:I→(z:P)×Read p.a p.h (A z))
  (base:∀z,TruncatedProbeMenu.Base→+*A z) (complete:∀i,(q i).2.item.Whole)
include active_ complete in
private theorem whole_budget (i:I):mass p.a p.h/16≤power (q i).2.item:=
  ((q i).2.item.whole_price (p.packing active_).positive (complete i)).ge
include base complete in
theorem whole_path {State:Type} {c:ℕ} (D:Receiver (fun i=>(q i).2.width) (p.literalWord active_ A q) State c)
    {s tr tr' flag flag'} (l:D.Run false s tr flag) (r:D.Run true s tr' flag')
    (zero:flag=p.parity false) (one:flag'=p.parity true):
    ∃state∈tr,∃path∈(D.view state).paths,mass p.a p.h/16<(D.view state).k+path.sum ∧
      mass p.a p.h/16+1-c≤path.sum:=
  p.literal_path active_ A q base (whole_budget p active_ A q complete) D l r zero one
include base complete in
theorem whole_box [Fintype I] [DecidableEq I] {d u:ℕ} {ps:List (List ℕ)}
    {out:Box (fun i=>2^(q i).2.width)→FinitePrecision.Word u}
    (g:ProfileGate (fun i=>2^(q i).2.width) ps u out) (one:1≤u)
    (right:∀j:Bool,narrow one (out (fun i=>asPoint (p.literalWord active_ A q i j)))=((p.parity j).toNat:FinitePrecision.Word 1))
    (depth:0<d) (ht:∀a∈ps,a.length≤d):
    ∃path∈ps,mass p.a p.h/16≤depthOfSchedule path ∧ ∃e∈path,
      2^((mass p.a p.h/16)/d+(if (mass p.a p.h/16)%d=0 then 0 else 1))-1≤e:=by
  have lower:=p.positive_price active_
  have positive:0<mass p.a p.h/16:=lower.trans_le (Nat.div_le_div_left (by decide:16≤16*64) (by decide))
  exact p.literal_box active_ A q base (whole_budget p active_ A q complete) g one right positive depth ht
end SourcePair
end Paper7.OrdinaryMenuPublic.Observations

namespace Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
open DefinitionalCNF OrdinaryPermissions FinitePrecision OrdinaryMenuReceiver
open scoped Classical
variable {X:Type} [Fintype X] [DecidableEq X] (s:Source X)
  {P I:Type} (A:P→Type) [∀p,CommRing (A p)] (base:∀p,TruncatedProbeMenu.Base→+*A p)
  (q:I→(p:P)×s.Read (A p)) (pair_:Bool→s.SignsFile)
  (whole:∀i,(q i).2.price=s.probePower)
include whole base in
theorem whole_agreement (i:I):AgreeAt s.probePower (words s A q pair_ i):=by
  rw [←whole i]
  exact coordinate_agree (q i).2.coordinate (fun b=>(q i).2.value (pair_ b))
    (fun b=>Target.divides s (base _) (q i).2.actual (pair_ b))
include whole base in
theorem whole_charged {K:Type} {cap:ℕ} (D:Receiver (fun i=>(q i).2.width) (words s A q pair_) K cap)
    {start tr v tr' w} (r:D.Run false start tr v) (u:D.Run true start tr' w) (different:v≠w):
    ∃x∈tr,∃a∈(D.view x).paths,s.probePower<(D.view x).k+a.sum ∧ s.probePower+1-cap≤a.sum:=
  D.charged r u different s.probePower (s.whole_agreement A base q pair_ whole)
end Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
#print axioms Paper7.OrdinaryMenuPublic.Observations.Item.whole_price
#print axioms Paper7.OrdinaryMenuPublic.Observations.SourcePair.whole_path
#print axioms Paper7.OrdinaryMenuPublic.Observations.SourcePair.whole_box
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.whole_charged
