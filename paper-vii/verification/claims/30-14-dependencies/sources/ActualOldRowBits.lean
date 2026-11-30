import ActualOldRowLocator

namespace Paper7.DiagonalCompose.MeasuredEdges
open DefinitionalCNF PermissionDiagonalOrder NativeDfsControl.Files
open NativeDfsActive.Direct Paper7.DiagonalCompose.GeometryRootABI

theorem actualOriginalLeftAndX (h : SignedThree → Problem) :
    Prints (oldRequest : OldWire h → Word) (fun x =>
      tally (if x.1.2.val % 2 = 0 then x.1.1.n + x.1.2.val/2
        else x.1.1.n + total x.1.1.cnf + (Inverse.target (oldLocate x)).1.val)) ∧
    Prints (oldRequest : OldWire h → Word) (fun x =>
      [if x.1.2.val % 2 = 0 then false else
        (Paper7.GlobalLayout.CNFPorts.lit (literalAt x.1.1 (Inverse.target (oldLocate x)))).value.2]) := by
  let src := (oldRequest : OldWire h → Word)
  let i := fun x : OldWire h => x.1.2.val
  have raw : Prints src (fun a => a.1.1.toSigned.raw) := (copy src).first
  have ix : Prints src (fun a => tally (i a)) := (copy src).second
  have half : Prints src (fun a => tally (i a / 2)) :=
    NativePublicNumbers.quotient_from src i (fun _=>2) (fun _=>show 0<(2:Nat) by decide)
      ix (constant src (tally 2))
  have twice := NativePublicNumbers.scale src 2 (fun a=>i a/2) half
  have rem := NativePublicNumbers.sub src i (fun a=>2*(i a/2)) ix twice
  have test (a : OldWire h) : ((tally (i a - 2*(i a/2))).length=0) ↔ i a % 2=0 := by
    simp only [tally, List.length_replicate]
    have q := Nat.mod_add_div (i a) 2
    omega
  have vars : Prints src (fun a => tally a.1.1.n) :=
    raw.then_ ((measureField 0).reindex (fun a : OldWire h => a.1.1.toSigned))
  have hits : Prints src (fun a => tally (total a.1.1.cnf)) :=
    raw.then_ ((measureField 2).reindex (fun a : OldWire h => a.1.1.toSigned))
  have o := old_observers h
  constructor
  · apply (rem.ifEmpty (vars.tallyAdd half) ((vars.tallyAdd hits).tallyAdd o.1)).congr
    intro a
    by_cases z : a.1.2.val % 2 = 0
    · simp only [if_pos ((test a).mpr z), if_pos z]; rfl
    · simp only [if_neg (fun h => z ((test a).mp h)), if_neg z]
  · apply (rem.ifEmpty (constant src [false]) o.2).congr
    intro a
    by_cases z : a.1.2.val % 2 = 0
    · simp only [if_pos ((test a).mpr z), if_pos z]
    · simp only [if_neg (fun h => z ((test a).mp h)), if_neg z]

#print axioms actualOriginalLeftAndX
end Paper7.DiagonalCompose.MeasuredEdges
