import Paper7.OrdinaryMenuLocalMarkerPower
import Paper7.OrdinaryMenuLinearNamedSource

/-! The conservative single-symbol packet proof applies to each genuine group return of the original signed literal file, with the original fresh names, ports and node. -/
noncomputable section
namespace Paper7.MarkedSeats.LocalTemplates
open SourceSeats NativePackets MarkerBatch
open scoped Classical

theorem exact_integer {a r b b₀ h:ℕ} (i:Fin a) (g:Fin r) (half:b=2*b₀)
    (balanced:b₀*4=h*Fintype.card (Batch a)):
    wires (full a (pages a r b))/(16*(r*r))*(16*(r*r))=wires (full a (pages a r b)):=by
  obtain ⟨eight,parts⟩:=MarkedSeats.batch_eight (Nat.zero_lt_of_lt i.isLt)
  apply Nat.div_mul_cancel
  refine ⟨Fintype.card (Sites h i g)*eight,?_⟩
  rw [←marked_count i g half balanced,parts]
  ring
#print axioms exact_integer
end Paper7.MarkedSeats.LocalTemplates

namespace Paper7.OrdinaryMenuPublic
open SourceSeats SourceFilling SourceHost SourceFormula NativeNetwork NativePackets ModeLabels
open scoped Classical BigOperators
variable {a h:ℕ} {U V R:Type} [Fintype U] [Fintype V] [CommRing R]
  (own:U×Bool→V) (l:V→Word a 64) (c:U→Word a 64) (T:OrdinaryMenu.Tensors own R)
  (names:Order U) (ha:0<a) (fit:∀x y,adjust (oldLoad own l c x y)≤height a (OrdinaryMenu.baselineQuarter a h))

theorem local_group {n:ℕ} (i:Fin a) (t:FinitePrecision.Word (a+1)) (z:R) (φ:TruncatedProbeMenu.Base→+*R)
    (active:Active i.val t) (β:Observations.Address a h i n) (g:Fin 64):
    (2:R)^(Observations.mass a h/(16*(64*64)))∣Observations.child own l c names ha fit T i t z β g:=
  MarkedSeats.LocalTemplates.physical_child (halves (h:=h) ha) i g (OrdinaryMenu.baseline (h:=h) own l c T)
    (base own l c fit names) (row own l c _) (colWord own l c _) (base_cell own l c fit names)
    rfl (OrdinaryMenu.marker_balance a h ha) t z φ active β

namespace LinearSource
open DefinitionalCNF OrdinaryMenuCore.Padded OrdinaryPermissions CNFCloning Boundary.Scheduled
variable {X:Type} [Fintype X] [DecidableEq X] (s:Source X) (G:CNF X) (eq_:incidences s.F=incidences G)

theorem literal_local {n:ℕ} (i:Fin s.dim_) (t:FinitePrecision.Word (s.dim_+1)) (z:R)
    (φ:TruncatedProbeMenu.Base→+*R) (active:Active i.val t) (β:Observations.Address s.dim_ (blocks s) i n) (g:Fin 64):
    (2:R)^(SourceSchedule.physical s.level_/(16*(64*64)))∣numerical s G eq_ (.group i t active z β g):=by
  rw [←mass_eq s]
  unfold numerical
  rw [LiteralMenu.value_eq]
  exact local_group (sideOwner s.F) s.rows s.cols (s.oldTables (R:=R) G) s.ports s.active (quarter_fits s) i t z φ active β g

#print axioms literal_local
end LinearSource
#print axioms local_group
end Paper7.OrdinaryMenuPublic
