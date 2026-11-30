import Paper7.OrdinaryMenuBareCommonQueries
import Paper7.OrdinaryMenuExplicitCNFCap

/-! The four public address fields agree across every permission word of the same order. Replacing the CNF argument of a query preserves every retained point, probe, coefficient and high-bit ordinal. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw.PublicQueries
open OrdinaryMenuPublic OrdinaryMenuPublic.LiteralFiles FiniteRoot FiniteRoot.PhysicalDigits
open NativeDfsControl NativeDfsControl.Files PermissionModulusSchedule

def requests (w:Files.Word) (s:FiniteRoot.Shape):Set Files.Word:=
  Set.range (fun z:s.High=>Explicit.address w (tally z.val.1.val.val) (tally z.val.2.1.val)
    (tally z.val.2.2.1.val) (tally z.val.2.2.2.val))

theorem occurs (l:Layout) (w q:Files.Word):q∈requests w (signedShape l) ↔
    ∃(t:(signedShape l).Node)(k:Fin ((signedShape l).many t))(c:Fin (degree l.variables_))
      (i:Fin ((signedShape l).width t)),(l.M / 16) ≤ i.val ∧
        Explicit.address w (tally t.val.val) (tally k.val) (tally c.val) (tally i.val)=q:=by
  constructor
  · rintro ⟨⟨⟨t,k,c,i⟩,hi⟩,word⟩
    exact ⟨t,⟨k.val,k.isLt.trans_le (Nat.min_le_left ..)⟩,c,i,hi,word⟩
  · rintro ⟨t,k,c,i,hi,word⟩
    exact ⟨(signedShape l).prescribed t k (signed_room l t) c i hi,word⟩

theorem common (j z:Job) (order:j.d=z.d) (l m:Layout)
    (left:l.p=formula j) (right:m.p=formula z) (w:Files.Word):
    requests w (signedShape l)=requests w (signedShape m):=
  congrArg (requests w) (address_shape j z order l m left right)

#print axioms occurs
#print axioms common
end Paper7.OrdinaryMenuDiagonal.PermissionRaw.PublicQueries
