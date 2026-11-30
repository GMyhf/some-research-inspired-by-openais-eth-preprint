import Paper7.OrdinaryMenuPermissionLinearDirectory
import Paper7.OrdinaryMenuShapeFilling

/-! Every original active order has a single public chronological host,
including the full ordered list of newly forced linear marker polarities. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw
open OrdinaryMenuPublic OrdinaryMenuPublic.LiteralFiles

theorem markers (j z:Job) (same:j.d=z.d):
    (LiteralFiles.fill (formula j)).raw=(LiteralFiles.fill (formula z)).raw ∧ Shape.forcedWord (formula j)=Shape.forcedWord (formula z):=
  Shape.fixed_files _ _ (Shape.graph _ _ (shape j z same).1 (shape j z same).2) (clock j z same)

#print axioms markers
end Paper7.OrdinaryMenuDiagonal.PermissionRaw
