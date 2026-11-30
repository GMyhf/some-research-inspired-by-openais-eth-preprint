import Paper7.AlgebraPermissionExposedCountShift

/-! Canonical cardinalities for the source formula and its used
subtype. Both counts are fixed at this interface, independently of
later finite enumerations of the same model subtypes. -/
namespace Paper7.PermissionExposedModelCount
open DefinitionalCNF CNFCloning PermissionExposedUsed PermissionExposedCountShift
open scoped Classical
attribute [local instance] Classical.propDecidable

noncomputable def source {n:ℕ} (F:CNF (Fin n)):=Fintype.card {x:Fin n→Bool // Holds F x}
noncomputable def core {n:ℕ} (F:CNF (Fin n)):=Fintype.card {z:Used F→Bool // Holds (trimmed F) z}
theorem resized {n:ℕ} (F:CNF (Fin n)):value (core F) (decide ([]∈F)) (unused F) n=source F:=original F
theorem bound {n:ℕ} (F:CNF (Fin n)):source F<2^(n+1):=by
  have le_:source F≤2^n:=(Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool])
  have pos:0<2^n:=by positivity
  rw [pow_succ];omega
#print axioms resized
#print axioms bound
end Paper7.PermissionExposedModelCount
