import Paper7.OrdinaryMenuCountPhysicalSize

/-! Varying all old signs on a fixed incidence list preserves the literal
padded file size. The fresh-unit signs may be chosen independently. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.CountSchedule
open DefinitionalCNF OrdinaryPermissions CNFCloning SourceFormula OrdinaryMenuPublic
open OrdinaryMenuCore.Padded
variable {X:Type} [Fintype X] {k:ℕ} {F G:CNF X}

theorem signed_size (same:OrdinaryPermissions.incidences F=OrdinaryPermissions.incidences G)
    (s t:Fin k→Bool):size (X:=X⊕Fin k) (OrdinaryMenuCore.Padded.host (X:=X) (k:=k) G t)=
      size (X:=X⊕Fin k) (OrdinaryMenuCore.Padded.host (X:=X) (k:=k) F s):=by
  have length_:F.length=G.length:=by
    simpa only [OrdinaryPermissions.incidences,List.length_map] using congrArg List.length same
  simp only [size,OrdinaryMenuCore.Padded.rows,length_]

variable [DecidableEq X] (F:CNF X) (vars:Order X) (ports:Order (Position F))
  (big:SourceSchedule.cutoff 3≤level F) (degree:∀v,occurrences F v≤3)
  (width:∀c∈F,c.length≤3)
local notation "row₀" => NamedD.oldLabel F vars ports (dim F)
local notation "col₀" => NamedD.subdivisionLabel F vars ports (dim F)
include big degree width in
theorem signed_actual_size (name:Fin k≃Additional (h:=batches F) F row₀ col₀)
    (G:CNF X) (same:OrdinaryPermissions.incidences F=OrdinaryPermissions.incidences G)
    (t:Fin k→Bool):size (X:=X⊕Fin k) (OrdinaryMenuCore.Padded.host (X:=X) (k:=k) G t)=addedSize F:=by
  exact (signed_size same (OrdinaryMenuCore.Padded.fixed (a:=dim F) (r:=64) (h:=batches F) F row₀ col₀ name) t).trans
    (actual_size F vars ports big degree width name)

end Paper7.OrdinaryMenuThreshold.CountSchedule
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.signed_size
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.signed_actual_size
