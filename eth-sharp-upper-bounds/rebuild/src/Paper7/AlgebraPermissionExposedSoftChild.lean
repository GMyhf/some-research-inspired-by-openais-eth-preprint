import Paper7.AlgebraPermissionExposedSoftRows
import Paper7.AlgebraPermissionUniversalMatrix
import Paper7.FinitePrecisionExposingRouting

/-! At the original nonreflected negative-one address each actual pin
contributes its sign-dependent odd factor. The core carries the
unmodified directed edge contraction, including all private unit rows. -/
namespace Paper7.PermissionExposedSoftChild
open Finset NativeNetwork NativeCauchy NativePackets NativeTiles ModeLabels ExposedOrdinary
  SubdivisionSpin ZeroMode PermissionUniversalLocal PermissionUniversalVertex
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
variable {R E V U:Type} [CommRing R] [Fintype E] [Fintype V] [Fintype U]
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R) (pol:U→Bool) {a B d r n:ℕ}
  (F:Packing (network own T pol) a B) (O:Ownership F d r) (s:Symbols B r) (small:d<a)
  (t:FinitePrecision.Word (a+1)) (lab:Printed O.tiles s) (ac:Active d t) (P:Plan own T pol F O t) (g:Fin r)
local notation "D" => binary own T pol
local notation "H" => Hard own T pol F O t P g
local notation "Bₚ" => Pin own T pol F O g
local notation "X" => coding own T pol F O s small t lab ac P g

noncomputable def unitFactor:R:=∏u:Bₚ,if pol u.val then (-1:R) else 3

theorem signed_pins:
    (∑k:Bₚ→Bool,∏u:Bₚ,PermissionUniversalSoft.kernel (-1:R) (pol u.val) (k u))=unitFactor own T pol F O g:=by
  change _=∏u:Bₚ,if pol u.val then (-1:R) else 3
  rw [←Fintype.prod_sum];apply prod_congr rfl;intro u _
  cases pol u.val <;> simp [PermissionUniversalSoft.kernel];ring

theorem hard_sum:
    (∑h:H→Bool,PermissionExposedSoftRows.hard own T pol F O t P g (-1:R) h)=
      if g=P.core then PermissionUniversalSoft.soft (weights own T) (PermissionUniversalSoft.edge (-1:R)) else 1:=by
  by_cases he:g=P.core
  · subst g;rw [if_pos rfl,←assemble own T,←((coreEdge own T pol F O t P).arrowCongr (Equiv.refl Bool)).sum_comp]
    apply sum_congr rfl;intro x _
    rw [PermissionExposedSoftRows.hard,←(coreRow own T pol F O t P).prod_comp];rfl
  · rw [if_neg he]
    letI : IsEmpty H:=⟨fun e=>he e.property.symm⟩
    letI : IsEmpty (Old own T pol F O g):=⟨fun v=>he (v.property.symm.trans (P.hardOwner v.val))⟩
    simp [PermissionExposedSoftRows.hard]

include lab ac in
theorem matched (z:R) (matrix:PermissionUniversalRouting.Matched (NativePackets.weights F.P t z) t (-1:R)):
    contraction (SelectedRecurrence.childNet s small t z F O (empty s d n) g)=
      unitFactor own T pol F O g*(if g=P.core then PermissionUniversalSoft.soft (weights own T) (PermissionUniversalSoft.edge (-1:R)) else 1):=by
  rw [physical F O D s small t z (-1:R) matrix lab g,←(X).sum_comp,Fintype.sum_prod_type]
  simp_rw [PermissionExposedSoftRows.rows_value,←mul_sum]
  rw [←sum_mul,signed_pins,hard_sum,mul_comm]

#print axioms signed_pins
#print axioms hard_sum
#print axioms matched
end Paper7.PermissionExposedSoftChild
