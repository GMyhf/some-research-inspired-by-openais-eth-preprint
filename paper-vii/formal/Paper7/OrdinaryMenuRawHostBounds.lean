import Paper7.OrdinaryMenuPermissionRaw

/-! The original bare input is decoded into the exact declared CNF to
which the global three-occurrence and raw-length bounds already apply. -/
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw
open CNFCloning
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParitySignedHost.raw PermissionDiagonalOrder.total

theorem ready (j:Job):GlobalParityHostBounds.Ready (formula j).F:=by
  dsimp only [formula,CubeFiles.formula]
  exact GlobalParityHostBounds.formed j.d j.K j.s

theorem occurrences (j:Job):∀v,Fintype.card (Fiber (formula j).F v)≤3:=(ready j).1

#print axioms ready
#print axioms occurrences
end Paper7.OrdinaryMenuDiagonal.PermissionRaw
