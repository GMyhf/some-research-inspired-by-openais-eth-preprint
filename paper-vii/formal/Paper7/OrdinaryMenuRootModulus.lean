import Paper7.OrdinaryMenuRootScale

/-! The dyadic clock is only a representation of the root size. At the
actual number of source records it selects the same extension degree,
the same first irreducible word and the same lifted monic polynomial. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
open PermissionModulusSchedule PermissionModulusOriginal OrdinaryMenuDecode
variable (q : Layout) (δ : ℕ) (active : SourceSchedule.cutoff δ≤lam q.p)

include active in
theorem actual_degree : degree q.scale=degree q.variables_ := by
  have pos:=q.pos
  change 0<2*(lam q.p/131072) at pos
  have size : 2≤q.variables_ := by
    by_contra! h
    have small:=Nat.clog_mono_right 2 (show q.variables_≤1 by omega)
    rw [q.record_log δ active,Nat.clog_one_right] at small
    omega
  change degree (2^lam q.p)=degree q.variables_
  rw [←q.record_log δ active]
  exact dyadic_degree size

include active in
theorem actual_modulus :
    PermissionModulusOriginal.number q.scale=PermissionModulusOriginal.number q.variables_ ∧
    PermissionModulusLift.lifted q.scale=PermissionModulusLift.lifted q.variables_ :=
  ⟨number_equal (q.actual_degree δ active),identical (q.actual_degree δ active)⟩

end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.actual_modulus
