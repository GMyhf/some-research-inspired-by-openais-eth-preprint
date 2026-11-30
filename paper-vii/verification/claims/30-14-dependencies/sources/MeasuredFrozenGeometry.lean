import FrozenIndexedWireFields

namespace Paper7.DiagonalCompose.MeasuredEdges
open DefinitionalCNF NativeDfsActive NativeDfsActive.Direct NativeDfsControl.Files
open Paper7.DiagonalCompose.GeometryRootABI Paper7.DiagonalFrontend
open FrozenReferenceOrder FullCloneCertificate PermissionDiagonalOrder

theorem realEdgeCount {n : Nat} (F : CNF (Fin n)) (g : OriginalGraph)
    (order : NativeRowsAgreement F g) :
    g.E = 2*(total F+2*(n+total F)) := by
  let raw := DirectoryRaw.forgetIndices F
  let rows := selectedRows n raw (reference F)
  change g.E=2*rows.length ∧ _ at order
  calc
    g.E = 2*rows.length := order.1
    _ = (CompactGraphRows.allRows 0 rows).length := (CompactGraphRows.count 0 rows).symm
    _ = 2*(total F+2*Fintype.card (CNFCloning.Clone F)) := FrozenOrdinalCoverage.rows_length F 0
    _ = 2*(total F+2*(n+total F)) := by rw [CNFCloning.clone_card, Fintype.card_fin]; rfl

theorem edgeCountOnExactRows (h : Signed → Problem) (order : ∀q,NativeRowsAgreement q.cnf (h q).g) :
    Prints Signed.raw (fun q => tally (h q).g.E) :=
  edgeCount_of_alignment h (fun q => realEdgeCount q.cnf (h q).g (order q))

theorem rowOnExactRows (h : Signed → Problem)
    (order : ∀q,NativeRowsAgreement q.cnf (h q).g)
    (vshape : ∀ q, (h q).g.V = (q.n+total q.cnf)+q.cnf.length+(q.n+total q.cnf))
    (hshape : ∀ q, (h q).g.H = 1+(total q.cnf+2*(q.n+total q.cnf)))
    (leftId : Prints (request Signed.raw) (fun a : At h => tally ((h a.1).g.x a.2).val))
    (flagX : Prints (request Signed.raw) (fun a : At h => [(h a.1).g.X a.2])) :
    Prints (request Signed.raw) (fun a : At h =>
      NativePhysicalSlots.File.edgeRow (NativeGraphTrial.endpoints (h a.1).g.x (h a.1).g.y)
        (h a.1).g.Y (h a.1).g.X a.2.val) :=
  measuredRow h vshape hshape
    (fun a => (right_and_flag a.1.cnf (h a.1).g (order a.1) a.2).1)
    (fun a => (right_and_flag a.1.cnf (h a.1).g (order a.1) a.2).2)
    leftId flagX

#print axioms realEdgeCount
#print axioms edgeCountOnExactRows
#print axioms rowOnExactRows
end Paper7.DiagonalCompose.MeasuredEdges
