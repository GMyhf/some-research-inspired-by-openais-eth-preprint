import Paper7.OrdinaryMenuOriginalLinearQueries
import Paper7.OrdinaryMenuOriginalBareBits

/-! The same numerical four-field address is available on the raw Hamiltonian permission word. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsSchedule
open PermissionModulusSchedule PermissionJetRingRegisters
namespace FixedSigns.Original
open LiteralFiles LiteralFiles.Explicit LiteralFiles.Layout LiteralFiles.Layout.RootJob
private abbrev three : 3≤3:=by decide
theorem all_points {T:Files.Word→Bool} (read:∀q:Query,T (address_ q)=answer q)
    (a:Host) (t:((root a).grid three).z.points) (q:Fin (((root a).grid three).count t))
    (c:Fin (degree (root a).l.scale)) (i:Fin (((root a).grid three).w t)) (high:(root a).l.M/16 ≤ i.val):
    T (address (file a) (tally t.val.val) (tally q.val) (tally c.val) (tally i.val))=
      Linear.Original.numerical three (root a) t q c i:=by
  obtain ⟨k,rfl⟩:∃k:Fin (many three (root a)),point three ⟨root a,k⟩=t:=
    (Point.Menu.order (widthA three (root a)) (widthU three (root a))).surjective t
  let z:High_ three:=⟨⟨⟨⟨⟨root a,k⟩,q⟩,c⟩,i⟩,decide_eq_false (Nat.not_lt.mpr high)⟩
  obtain ⟨v,_,at_,num⟩:=FixedSigns.all_addresses a z rfl
  exact (congrArg T at_).symm.trans ((read v).trans num)
#print axioms all_points
end FixedSigns.Original
end Paper7.OrdinaryMenuPublic
