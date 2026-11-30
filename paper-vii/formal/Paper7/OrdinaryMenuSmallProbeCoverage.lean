import Paper7.OrdinaryMenuSmallLinearProbe
import Paper7.OrdinaryMenuSmallBoundaryProbe
import Paper7.OrdinaryMenuOriginalProbeClocks

/-! Name every ordinal of the entire original prescribed probe list at
every retained point on both original layouts. The finite banks keep all
ordinals and all nominally high digits. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
open NativeDfsControl NativeDfsControl.Files NativeDfsSchedule PermissionModulusSchedule
open scoped Classical
namespace Shape
theorem count_all (h:Shape) (t:h.Node):h.many t=1+h.E*(2*2^h.a-1):=rfl
end Shape
namespace Linear
variable {δ b:ℕ}
theorem room (x:Sources δ b) (t:(shape x).Node):(shape x).many t≤2^degree (shape x).s:=by
  rw [Shape.count_all]
  exact file_probes (layout x)
def every (x:Sources δ b) (t:(shape x).Node) (j:Fin ((shape x).many t)) (c:Fin (degree (shape x).s))
    (i:Fin ((shape x).width t)) (high:(shape x).cut ≤ i.val):Q δ b:=
  ⟨x,(shape x).prescribed t j (room x t) c i high⟩
theorem every_fields (x:Sources δ b) (t:(shape x).Node) (j:Fin ((shape x).many t)) (c:Fin (degree (shape x).s))
    (i:Fin ((shape x).width t)) (high:(shape x).cut ≤ i.val):
    (shape x).fields (every x t j c i high).2=pair (pair (tally t.val.val) (tally j.val)) (pair (tally c.val) (tally i.val)):=rfl
end Linear
namespace Positive
open OrdinaryMenuPublic.Boundary.Literal
variable {δ b:ℕ}
theorem room (x:Sources δ b) (t:(shape x).Node):(shape x).many t≤2^degree (shape x).s:=by
  rw [Shape.count_all]
  exact file_probes (geometry x)
def every (x:Sources δ b) (t:(shape x).Node) (j:Fin ((shape x).many t)) (c:Fin (degree (shape x).s))
    (i:Fin ((shape x).width t)) (high:(shape x).cut ≤ i.val):Q δ b:=
  ⟨x,(shape x).prescribed t j (room x t) c i high⟩
theorem every_fields (x:Sources δ b) (t:(shape x).Node) (j:Fin ((shape x).many t)) (c:Fin (degree (shape x).s))
    (i:Fin ((shape x).width t)) (high:(shape x).cut ≤ i.val):
    (shape x).fields (every x t j c i high).2=pair (pair (tally t.val.val) (tally j.val)) (pair (tally c.val) (tally i.val)):=rfl
end Positive
#print axioms Linear.room
#print axioms Positive.room
#print axioms Positive.ordinary_balance
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
