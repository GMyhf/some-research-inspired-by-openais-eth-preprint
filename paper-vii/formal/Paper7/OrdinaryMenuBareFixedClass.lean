import Paper7.OrdinaryMenuBareFixedReduction
import Paper7.OrdinaryMenuDigitPower
import Paper7.OrdinaryMenuPermissionLinearSeats

/-! The fixed-topology bare-permission query language has both directions
of the original counting-oracle power on polynomial-time decision machines. -/
namespace Paper7.OrdinaryMenuPublic.FixedSigns
open NativeDfsControl NativeDfsControl.Files OrdinaryMenuDiagonal.PermissionRaw LiteralFiles

theorem exact_class : ∃K:Files.Word→Bool,Correct K ∧ DigitClass K:=by
  obtain ⟨K,⟨machine⟩,yes⟩:=one
  have matched:Correct K:=fun q _=>yes q
  have hard:=all_counts matched
  obtain ⟨member,classes⟩:=OraclePost.complete machine hard
  exact ⟨K,matched,⟨⟨machine⟩,hard,member,classes,CountCases.equivalence machine hard⟩⟩

theorem one_layout (a b:Host) (same:a.val.d=b.val.d):
    wireBank (root a).l=wireBank (root b).l ∧ Shape.wires (formula a.val)=Shape.wires (formula b.val) ∧
      Shape.forcedWord (formula a.val)=Shape.forcedWord (formula b.val):=
  fixed_layout a.val b.val same (root a).cut (root b).cut

#print axioms one_layout
#print axioms exact_class
end Paper7.OrdinaryMenuPublic.FixedSigns
