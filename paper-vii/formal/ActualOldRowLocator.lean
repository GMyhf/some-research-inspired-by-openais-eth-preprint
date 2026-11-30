import MeasuredInverseFile
import MeasuredFrozenGeometry
import FrozenOriginalClause

namespace Paper7.DiagonalCompose.MeasuredEdges
open DefinitionalCNF PermissionDiagonalOrder NativeDfsControl.Files
open NativeDfsActive.Direct Paper7.DiagonalCompose.GeometryRootABI

/-- Original (not cycle) rows, retaining the actual global edge ordinal
on the one signed file. The reverse lookup is bounded by raw clause count. -/
abbrev OldWire (h : SignedThree → Problem) :=
    {a : At h // a.2.val < 2*total a.1.cnf}

def oldRequest {h : SignedThree → Problem} (x : OldWire h) : Word :=
  request (fun q : SignedThree => q.toSigned.raw) x.1

def oldLocate {h : SignedThree → Problem} (x : OldWire h) : Inverse.Locate :=
  ⟨x.1.1,⟨x.1.2.val / 2, by have := x.2; omega⟩⟩

theorem old_locator {h : SignedThree → Problem}
    :
    Prints (oldRequest : OldWire h → Word) (fun x =>
      pair (pair x.1.1.toSigned.raw (tally (Inverse.target (oldLocate x)).1.val))
        (tally (Inverse.target (oldLocate x)).2.val)) := by
  have source : Prints (oldRequest : OldWire h → Word) (fun x => x.1.1.toSigned.raw) :=
    (copy _).first
  have index : Prints (oldRequest : OldWire h → Word) (fun a => tally a.1.2.val) :=
    (copy _).second
  have ord : Prints (oldRequest : OldWire h → Word) (fun a => tally (a.1.2.val/2)) :=
    NativePublicNumbers.quotient_from _ (fun a : OldWire h => a.1.2.val) (fun _ => 2)
      (fun _ => show 0 < (2 : Nat) by decide) index (constant _ (tally 2))
  exact (source.both ord).then_ (Inverse.original_literal_locator.reindex oldLocate)

theorem old_observers (h : SignedThree → Problem) :
    Prints (oldRequest : OldWire h → Word) (fun x => tally (Inverse.target (oldLocate x)).1.val) ∧
    Prints (oldRequest : OldWire h → Word) (fun x => [(Paper7.GlobalLayout.CNFPorts.lit
      (literalAt x.1.1 (Inverse.target (oldLocate x)))).value.2]) := by
  obtain ⟨c,f,_⟩ := observedOldLiteral oldRequest (fun x : OldWire h => x.1.1)
    (fun x => Inverse.target (oldLocate x)) old_locator
  exact ⟨c,f⟩

#print axioms old_locator
#print axioms old_observers
end Paper7.DiagonalCompose.MeasuredEdges
