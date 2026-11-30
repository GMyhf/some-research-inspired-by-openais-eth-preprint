import WireDomainDispatch

namespace Paper7.DiagonalCompose.MeasuredEdges
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.Direct
open Paper7.DiagonalCompose.GeometryRootABI
open Paper7.DiagonalFrontend.FrozenReferenceOrder PermissionDiagonalOrder
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem exact_all_rows
    (h : SignedThree → Problem)
    (ord : ∀q, NativeRowsAgreement q.cnf (h q).g)
    (vshape : ∀q, (h q).g.V = (q.n+total q.cnf)+q.cnf.length+(q.n+total q.cnf))
    (hshape : ∀q, (h q).g.H = 1+(total q.cnf+2*(q.n+total q.cnf)))
    (leftCycle : Prints (rawWire ∘ Subtype.val (p := fun a : At h => oldTag a=false))
      (fun a => tally ((h a.val.1).g.x a.val.2).val))
    (XCycle : Prints (rawWire ∘ Subtype.val (p := fun a : At h => oldTag a=false))
      (fun a => [(h a.val.1).g.X a.val.2])) :
    Prints rawWire (fun a : At h => NativePhysicalSlots.File.edgeRow
      (NativeGraphTrial.endpoints (h a.1).g.x (h a.1).g.y)
      (h a.1).g.Y (h a.1).g.X a.2.val) := by
  let src := rawWire (h:=h)
  have raw : Prints src (fun a : At h => a.1.toSigned.raw) := (copy src).first
  have V : Prints src (fun a : At h => tally (h a.1).g.V) :=
    (raw.then_ (exactV.reindex (fun a : At h => a.1.toSigned))).congr
      (fun a => congrArg tally (vshape a.1).symm)
  have H : Prints src (fun a : At h => tally (h a.1).g.H) :=
    (raw.then_ (exactH.reindex (fun a : At h => a.1.toSigned))).congr
      (fun a => congrArg tally (hshape a.1).symm)
  have ix : Prints src (fun a : At h => tally a.2.val) := (copy src).second
  have half : Prints src (fun a : At h => tally (a.2.val/2)) :=
    NativePublicNumbers.quotient_from src _ (fun _=>2)
      (fun _=>show 0<(2:Nat) by decide) ix (constant src (tally 2))
  have twice := NativePublicNumbers.scale src 2 (fun a : At h=>a.2.val/2) half
  have rem := NativePublicNumbers.sub src _ _ ix twice
  have tag : Prints src (fun a : At h => [(h a.1).g.Y a.2]) := by
    apply (rem.ifEmpty (constant _ [false]) (constant _ [true])).congr
    intro a
    have m := Nat.mod_add_div a.2.val 2
    have bit := Nat.mod_lt a.2.val (by decide : 0 < 2)
    have w : a.2.val-2*(a.2.val/2)=a.2.val%2 := by omega
    have y := (right_and_flag a.1.cnf (h a.1).g (ord a.1) a.2).2
    rw [tally,List.length_replicate,w,y]
    by_cases z : a.2.val%2=0
    · simp [z]
    · have one : a.2.val%2=1 := by omega
      simp [one]
  have right : Prints src (fun a : At h => tally ((h a.1).g.y a.2).val) := by
    apply half.successor.congr
    intro a
    rw [(right_and_flag a.1.cnf (h a.1).g (ord a.1) a.2).1, Nat.add_comm]
  obtain ⟨left,X⟩ := joinCycle h ord leftCycle XCycle
  exact row_printer (fun q : SignedThree => q.toSigned.raw) h
    (size_print src _ V) (size_print src _ H) left right tag X

#print axioms exact_all_rows
end Paper7.DiagonalCompose.MeasuredEdges
