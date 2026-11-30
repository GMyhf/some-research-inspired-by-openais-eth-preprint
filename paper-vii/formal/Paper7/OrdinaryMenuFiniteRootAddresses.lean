import Paper7.OrdinaryMenuFiniteFormulas
import Paper7.NativeDfsPointFile
import Paper7.NativeDfsPublicProbeSource
import Paper7.AlgebraBridgeOrdinaryFinite

/-! The finite coordinates of a retained point of the original root.
The point's own sheet gives its probe count and its precision. The public
key stores the numerical value of the retained point and all three
remaining fields. No component depends on the spelling of a CNF. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsSchedule
open NativeMesh PermissionModulusSchedule
open scoped Classical

structure Shape where
  s:ℕ
  E:ℕ
  a:ℕ
  u:ℕ
  p:ℕ
  cut:ℕ

namespace Shape
abbrev Node (h:Shape):=Points h.a h.u
def width (h:Shape) (t:h.Node):ℕ:=Point.sheet h.E h.p t 7
def many (h:Shape) (t:h.Node):ℕ:=Point.sheet h.E h.p t 8
abbrev Codes (h:Shape):=(t:h.Node)×(Fin (min (h.many t) (2^degree h.s))×Fin (degree h.s)×Fin (h.width t))
abbrev High (h:Shape):={z:h.Codes//h.cut≤z.2.2.2.val}
instance (h:Shape):Finite h.High:=inferInstanceAs (Finite {z:h.Codes//h.cut≤z.2.2.2.val})

def data_ (h:Shape) (z:h.High):Probe.Data:=
  ⟨h.s,h.width z.val.1,1,z.val.2.1.val,z.val.2.1.isLt.trans_le (Nat.min_le_right _ _)⟩
def fields (h:Shape) (z:h.High):Files.Word:=
  pair (pair (tally z.val.1.val.val) (tally z.val.2.1.val))
    (pair (tally z.val.2.2.1.val) (tally z.val.2.2.2.val))

theorem tally_inj {a b:ℕ} (h:tally a=tally b):a=b:=by
  simpa only [tally,List.length_replicate] using congrArg List.length h

theorem fields_injective (h:Shape):Function.Injective h.fields:=by
  rintro ⟨⟨t,j,c,d⟩,small⟩ ⟨⟨t',j',c',d'⟩,small'⟩ eq_
  have pair_:=PermissionBridgeOrdinary.pair_injective eq_
  have front:=PermissionBridgeOrdinary.pair_injective pair_.1
  have back:=PermissionBridgeOrdinary.pair_injective pair_.2
  have node:t=t':=Subtype.ext (ZMod.val_injective _ (tally_inj front.1))
  cases node
  have pin:j=j':=Fin.ext (tally_inj front.2)
  have coeff:c=c':=Fin.ext (tally_inj back.1)
  have bit:d=d':=Fin.ext (tally_inj back.2)
  cases pin
  cases coeff
  cases bit
  rfl

def prescribed (h:Shape) (t:h.Node) (j:Fin (h.many t)) (room:h.many t≤2^degree h.s)
    (c:Fin (degree h.s)) (d:Fin (h.width t)) (eligible:h.cut≤d.val):h.High:=
  ⟨⟨t,⟨j.val,lt_min j.isLt (j.isLt.trans_le room)⟩,c,d⟩,eligible⟩

theorem prescribed_fields (h:Shape) (t:h.Node) (j:Fin (h.many t)) (room:h.many t≤2^degree h.s)
    (c:Fin (degree h.s)) (d:Fin (h.width t)) (eligible:h.cut≤d.val):
    h.fields (h.prescribed t j room c d eligible)=
      pair (pair (tally t.val.val) (tally j.val)) (pair (tally c.val) (tally d.val)):=rfl

#print axioms fields_injective
#print axioms prescribed_fields
end Shape
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
