import Paper7.OrdinaryMenuPermissionLinearOrder
import Paper7.OrdinaryMenuPermissionDirectory

/-! Entire signed permission cubes at the same public order have one old
incidence table, physical graph directory, chosen labels and linear clock.
The sign bits remain in the actual chronological formula. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw
open DefinitionalCNF OrdinaryPermissions OrdinaryMenuPublic OrdinaryMenuPublic.LiteralFiles
open GlobalParitySignedModels
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParitySignedHost.raw

theorem shape (j z:Job) (same:j.d=z.d):
    (formula j).n=(formula z).n ∧ Shape.table (formula j)=Shape.table (formula z):=by
  rcases j with ⟨d,K,clock,x,length,s,live⟩
  rcases z with ⟨e,J,time,y,len,t,read⟩
  change d=e at same
  subst e
  subst K
  subst J
  exact PermissionDirectory.same d _ s t

theorem directory (j z:Job) (same:j.d=z.d):
    (LiteralFiles.old (formula j)).raw=(LiteralFiles.old (formula z)).raw ∧ (LiteralFiles.old (formula j)).measured=(LiteralFiles.old (formula z)).measured ∧
    Shape.image (LiteralFiles.old (formula j))=Shape.image (LiteralFiles.old (formula z)) ∧ Shape.chosen (LiteralFiles.old (formula j))=Shape.chosen (LiteralFiles.old (formula z)) :=
  Shape.directory _ _ (shape j z same).1 (shape j z same).2

theorem clock (j z:Job) (same:j.d=z.d):lam (formula j)=lam (formula z):=by
  obtain ⟨n,t⟩:=shape j z same
  have m:(formula j).m=(formula z).m:=by simpa only [Shape.table,List.length_map] using congrArg List.length t
  have h:length_ (formula j)=length_ (formula z):=by rw [Shape.kept_length (formula j),Shape.kept_length (formula z),t]
  exact congrArg₂ PermissionUniversalSchedule.depth (congrArg₂ Nat.add n m) h

#print axioms shape
#print axioms directory
#print axioms clock
end Paper7.OrdinaryMenuDiagonal.PermissionRaw
