import Paper7.OrdinaryMenuSmallProbeCoverage

/-! Positive dimension alone fixes the physical clock on either original
layout. The arithmetical cutoff used here concerns only the size identity.
The supplied formula retains its own original degree promise. -/
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
open PermissionModulusSchedule
namespace Linear
variable {δ b:ℕ}
theorem physical_clock (x:Sources δ b):clock x=lam (name x):=
  file_level (layout x)
theorem physical_sheet (x:Sources δ b):
    NativePrinted.exponent (clock x) 0=(shape x).a ∧ (shape x).u=lam (name x)/131072:=
  original_mesh (name x) _ (physical_clock x)
theorem physical_modulus (x:Sources δ b):
    degree (shape x).s=degree (layout x).variables_ ∧
    PermissionModulusOriginal.number (shape x).s=PermissionModulusOriginal.number (layout x).variables_ ∧
    PermissionModulusLift.lifted (shape x).s=PermissionModulusLift.lifted (layout x).variables_:=
  modulus x (two_records _ _ (layout x).pos (physical_clock x))
end Linear
namespace Positive
open OrdinaryMenuPublic.Boundary.Literal
variable {δ b:ℕ}
theorem physical_clock (x:Sources δ b):clock x=lam (name x):=file_level (geometry x)
theorem physical_sheet (x:Sources δ b):
    NativePrinted.exponent (clock x) 0=(shape x).a ∧ (shape x).u=lam (name x)/131072:=
  original_mesh (name x) _ (physical_clock x)
theorem physical_modulus (x:Sources δ b):
    degree (shape x).s=degree (geometry x).obj.v ∧
    PermissionModulusOriginal.number (shape x).s=PermissionModulusOriginal.number (geometry x).obj.v ∧
    PermissionModulusLift.lifted (shape x).s=PermissionModulusLift.lifted (geometry x).obj.v:=
  modulus x (two_records _ _ (geometry x).active (physical_clock x))
end Positive
#print axioms Linear.physical_sheet
#print axioms Positive.physical_sheet
#print axioms Linear.physical_modulus
#print axioms Positive.physical_modulus
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
