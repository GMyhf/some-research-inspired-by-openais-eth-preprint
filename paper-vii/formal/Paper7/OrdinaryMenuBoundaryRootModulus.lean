import Paper7.OrdinaryMenuBoundaryRootSite
import Paper7.OrdinaryMenuRootModulus

/-! The physical positive-only file has the prescribed record count,
logarithm and lifted unramified modulus. Count its own wires against
their public names to compare the two integer expressions for the clock. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
open LiteralFiles LiteralFiles.Layout OrdinaryMenuDecode
open PermissionModulusSchedule PermissionModulusOriginal
open scoped Classical
variable {δ:ℕ} (three:3≤δ) (j:Job (δ:=δ))
theorem records_eq : (obj three j).v=j.l.variables_ := by
  let n:=geometry j three
  let names:=WireHeight.names copies_ j.l.p
  let all_:Fin names.n ≃ Fin j.l.M:=names.name.trans (n.obj.edges.symm.trans (finCongr (mass j three)))
  have counted:Fintype.card (Fin names.n)=Fintype.card (Fin j.l.M):=Fintype.card_congr all_
  simp only [Fintype.card_fin] at counted
  change M0 j.l.p+(Literal.data_ j.l.p).fresh*2=j.l.M at counted
  have bal:=balance j.l
  change s0 j.l.p+(Literal.data_ j.l.p).fresh*2=j.l.variables_
  omega
theorem physical_level : Nat.clog 2 (obj three j).v=lam j.l.p := by
  rw [records_eq three j]
  exact record_log j.l δ j.cut
theorem degree_eq : degree j.l.scale=degree (obj three j).v := by
  rw [records_eq three j]
  exact j.l.actual_degree δ j.cut
theorem modulus_eq : PermissionModulusOriginal.number j.l.scale=PermissionModulusOriginal.number (obj three j).v ∧
    PermissionModulusLift.lifted j.l.scale=PermissionModulusLift.lifted (obj three j).v :=
  ⟨number_equal (degree_eq three j),identical (degree_eq three j)⟩
end Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.records_eq
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.modulus_eq
