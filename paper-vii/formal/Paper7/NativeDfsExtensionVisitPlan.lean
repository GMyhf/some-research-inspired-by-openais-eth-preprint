import Paper7.NativeDfsExtensionGroupRun
import Paper7.NativeDfsExtensionAddress
import Paper7.NativeDfsExtensionMeshValues
/-! The original physical cursor's own visited choices index the partial
sum and the issued ticket in the actual selected order. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Contour
open NativeDfsControl NativeDfsControl.Files
open NativeDfsActive (Visit wrap)
open NativeDfsActive.Control (Pick prefixValue ticketFor yieldedTicket)
open Physical
namespace Bank
abbrev Position := NativeDfsBudget.Masked.Runtime.Cursor.Visit
abbrev Position.mk := NativeDfsBudget.Masked.Runtime.Cursor.Visit.mk
end Bank
structure VisitPlan where
  profile : BinaryProfile
  visit : Visit
  positive : 0<visit.w
  room : visit.ordinal<2^profile.e
abbrev VisitPlan.R (v:VisitPlan):=Element v.profile.toProfile v.visit.w
abbrev VisitPlan.Pick (v:VisitPlan):=NativeDfsActive.Control.Pick v.visit
abbrev VisitPlan.use (v:VisitPlan):Use:=⟨v.profile,v.visit.w,v.positive⟩
def VisitPlan.ticket (v:VisitPlan) (a:v.Pick):Ticket:=⟨v.profile,ticketFor v.visit v.positive a,v.room⟩
def VisitPlan.acc (v:VisitPlan) (value:v.Pick→v.R) (i:ℕ):v.R:=
  ((NativeDfsBudget.Masked.Runtime.Cursor.menu v.visit.point.bank i).map value).sum
def VisitPlan.cursor (v:VisitPlan) (value:v.Pick→v.R) (tail:Files.Word) (i:ℕ):Physical.Cursor:=
  ⟨v.profile,v.visit,v.positive,i,v.acc value i,tail⟩
def VisitPlan.done_ (v:VisitPlan) (x:v.R) (tail:Files.Word) := wrap .probeDone
  (Files.pair v.profile.bytes (Files.pair (Leaf.block v.use x) (Files.pair v.visit.q.rootDims tail)))
def VisitPlan.bank (v:VisitPlan) := v.visit.point.bank
abbrev VisitPlan.select_ (v:VisitPlan) (i:ℕ) (hit:(Bank.Position.mk v.bank i).yielded=true):v.Pick:=
  NativeDfsBudget.Masked.Runtime.Cursor.select_ v.bank i hit
theorem VisitPlan.skip (v:VisitPlan) (value:v.Pick→v.R) (i:ℕ) (off:(Bank.Position.mk v.bank i).yielded=false):
    v.acc value (i+1)=v.acc value i:=by
  unfold VisitPlan.acc;rw [NativeDfsBudget.Masked.Runtime.Cursor.next_menu,NativeDfsBudget.Masked.Runtime.Cursor.atVisit,
    dif_neg (by rw [show (Bank.Position.mk v.visit.point.bank i).yielded=false from off];decide),List.append_nil]
theorem VisitPlan.hit (v:VisitPlan) (value:v.Pick→v.R) (i:ℕ) (on_:(Bank.Position.mk v.bank i).yielded=true):
    v.acc value (i+1)=v.acc value i+value (v.select_ i on_):=by
  change (NativeDfsBudget.Masked.Runtime.Cursor.Visit.mk v.visit.point.bank i).yielded=true at on_
  unfold VisitPlan.acc;rw [NativeDfsBudget.Masked.Runtime.Cursor.next_menu,NativeDfsBudget.Masked.Runtime.Cursor.atVisit,
    dif_pos on_,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
  rfl
attribute [local irreducible] NativeDfsActive.NodePoint.bank NativeDfsBudget.Masked.Runtime.Cursor.Frame.bytes

theorem VisitPlan.first (v:VisitPlan) (first_:v.visit.q.g=0) (i:ℕ) (hit:(Bank.Position.mk v.bank i).yielded=true)
    (values:v.Pick→v.R) (tail:Files.Word):
    let r:=v.cursor values tail i
    Files.pair v.profile.bytes r.group=(groupFrame (v.ticket (v.select_ i hit)) 0 1 r.pending).source:=by
  let z:=yieldedTicket v.visit v.positive i hit
  have same:z.change 0=z:=by rw [←first_];rfl
  change Files.pair _ (Files.pair (Files.pair v.visit.file (Bank.Position.mk v.bank i).words) _)=
    Files.pair _ (Files.pair (z.change 0).file _)
  rw [same,NativeDfsActive.Ticket.file]
  rw [show z.address=(Bank.Position.mk v.bank i).words from NativeDfsActive.Control.exact_address ..]
  rfl
end Paper7.NativeDfsExtension.Contour
