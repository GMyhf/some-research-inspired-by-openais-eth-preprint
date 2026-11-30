import Paper7.OrdinaryMenuCountPhysicalSize
import Paper7.OrdinaryMenuMaskedCount

/-! Select the threshold width from the old permission file before
choosing any signs. On each such joined host the named D schedule is
active and the actual number of records is linear in that width. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.CountSchedule
open DefinitionalCNF OrdinaryPermissions CNFCloning SourceFormula HCSwitch PermanentEncoding HCPermissions
open OrdinaryMenuPermission OrdinaryMenuPublic OrdinaryMenuCore.Padded
open scoped Classical

theorem comparator_active (n : ℕ) (many : 2^(SourceSchedule.cutoff 3)≤n) :
    SourceSchedule.cutoff 3≤level (OrdinaryMenuThreshold.fixed n) := by
  apply large_level _ n many
  exact (OrdinaryMenuThreshold.linear_size (fun _ : Fin n=>false)).1.trans (Nat.le_add_left _ _)

variable {m K : ℕ} (root : Fin (OrdinaryMenuPermission.N m)) (rep : Edge (Full m)→Fin K)
def chosenWidth (more : ℕ) :=
  max (max (2^(SourceSchedule.cutoff 3)) (size (OrdinaryMenuPermission.fixed root rep))) more
local notation "w" => chosenWidth root rep
local notation "Sₕ" => OrdinaryMenuPermission.fixed root rep

theorem chosen_active (more : ℕ) : SourceSchedule.cutoff 3≤level (common root rep (w more)) := by
  have threshold:2^(SourceSchedule.cutoff 3)≤w more:=(Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
  apply large_level _ _ threshold
  have low: w more≤(OrdinaryMenuThreshold.fixed (w more)).length :=
    (OrdinaryMenuThreshold.linear_size (fun _ : Fin (w more)=>false)).1
  have rows_:(common root rep (w more)).length=(OrdinaryMenuThreshold.fixed (w more)).length+(Sₕ).length:=by
    simp [common,joined,rename]
  unfold size
  rw [rows_]
  omega

theorem chosen_size (more : ℕ) :
    w more≤addedSize (common root rep (w more)) ∧
      addedSize (common root rep (w more))≤371496*(w more+1) := by
  have scale : size Sₕ≤w more:=(Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  exact common_size (C:=1) root rep (w more) (by omega)

def OnFile {X:Type} [Fintype X] (F:CNF X) (n C:ℕ):Prop:=
  ∀(vars:Order X) (ports:Order (Position F)),let row:=NamedD.oldLabel F vars ports (dim F)
  let col:=NamedD.subdivisionLabel F vars ports (dim F)
  ∀{k:ℕ}(name:Fin k≃Additional (X:=X) (a:=dim F) (r:=64) (h:=batches F) F row col),
    let measure:=size (X:=X⊕Fin k) (OrdinaryMenuCore.Padded.host (k:=k) F
      (OrdinaryMenuCore.Padded.fixed (a:=dim F) (r:=64) (h:=batches F) F row col name))
    n≤measure ∧ measure≤C*(n+1)
private theorem on_file {X:Type} [Fintype X] [DecidableEq X] (F:CNF X) (n C:ℕ)
    (big:SourceSchedule.cutoff 3≤level F) (deg:∀v,occurrences F v≤3) (wid:∀c∈F,c.length≤3)
    (limit:n≤addedSize F ∧ addedSize F≤C*(n+1)):OnFile F n C:=by
  intro vars ports
  dsimp only
  intro k name
  rw [actual_size F vars ports big deg wid name]
  exact limit
attribute [local irreducible] OnFile
theorem literal_size (more:ℕ):OnFile (common root rep (w more)) (w more) 371496:=
  on_file (common root rep (w more)) (w more) 371496 (chosen_active root rep more)
    (common_degree root rep (w more)) (common_width root rep (w more)) (chosen_size root rep more)
theorem comparator_literal_size (n:ℕ) (many:2^(SourceSchedule.cutoff 3)≤n):
    OnFile (OrdinaryMenuThreshold.fixed n) n 370823:=
  on_file _ n 370823 (comparator_active n many) (OrdinaryMenuThreshold.degree (fun _:Fin n=>false))
    (OrdinaryMenuThreshold.width (fun _:Fin n=>false)) (comparator_size n)
end Paper7.OrdinaryMenuThreshold.CountSchedule
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.chosen_active
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.literal_size

#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.comparator_literal_size
