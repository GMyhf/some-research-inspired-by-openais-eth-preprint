import ChronologyCycleFields

noncomputable section
namespace Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open NativeDfsControl.Files NativeDfsActive.Direct DefinitionalCNF PermissionDiagonalOrder
open Paper7.DiagonalCompose.GeometryRootABI
open Paper7.DiagonalFrontend.FrozenReferenceOrder

def OfCycle {G : SignedThree → Problem}
    (es : ∀ q, (G q).g.E=2*total q.cnf+4*(q.n+total q.cnf))
    (a : {a : At G // oldTag a=false}) : CycleWire :=
  ⟨a.val.1,a.val.2.val,Nat.le_of_not_lt (of_decide_eq_false a.property),by
    exact a.val.2.isLt.trans_eq (es a.val.1)⟩

/-- The physical alternate requires no supplied cycle printers. If the
chosen graph's endpoints agree with its numeric chronology, the earlier
exact row assembler applies. This is not an assertion that the frozen
noncomputable order is chronology. -/
theorem rows_of_alignment
    (G : SignedThree → Problem)
    (order : ∀ q, NativeRowsAgreement q.cnf (G q).g)
    (es : ∀ q, (G q).g.E=2*total q.cnf+4*(q.n+total q.cnf))
    (vshape : ∀ q, (G q).g.V=(q.n+total q.cnf)+q.cnf.length+(q.n+total q.cnf))
    (hshape : ∀ q, (G q).g.H=1+(total q.cnf+2*(q.n+total q.cnf)))
    (align : ∀ a : {a : At G // oldTag a=false},
      cycleLeft (OfCycle es a)=((G a.val.1).g.x a.val.2).val ∧
      cycleX (OfCycle es a)=(G a.val.1).g.X a.val.2) :
    Prints rawWire (fun a : At G => NativePhysicalSlots.File.edgeRow
      (NativeGraphTrial.endpoints (G a.1).g.x (G a.1).g.y)
      (G a.1).g.Y (G a.1).g.X a.2.val) := by
  exact exact_all_rows G order vshape hshape
    ((actual_cycle_fields.1.reindex (OfCycle es)).congr (fun a=>congrArg tally (align a).1))
    ((actual_cycle_fields.2.reindex (OfCycle es)).congr (fun a=>congrArg (fun v : Bool=>[v]) (align a).2))

#print axioms rows_of_alignment
end Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical