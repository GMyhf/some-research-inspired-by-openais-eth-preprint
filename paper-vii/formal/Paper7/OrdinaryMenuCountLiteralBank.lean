import Paper7.OrdinaryMenuCountRealSize
import Paper7.OrdinaryMenuLiteralObservations
import Paper7.OrdinaryMenuFreshOrder

/-! The threshold-family observer receives every actual low word of the
single numbered signed file. Its source and destination are the same for
each choice of threshold bits and Hamiltonian permissions. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.Masked.Named
open DefinitionalCNF OrdinaryPermissions CNFCloning OrdinaryMenuPublic OrdinaryMenuCore.Padded
open scoped Classical
variable {X:Type} [Fintype X] [DecidableEq X] {F:CNF X} (S:Named F)

abbrev row:=NamedD.oldLabel F S.vars S.ports (CountSchedule.dim F)
abbrev col:=NamedD.subdivisionLabel F S.vars S.ports (CountSchedule.dim F)
abbrev directory:=completionOrder (h:=CountSchedule.batches F) F S.row S.col
abbrev signs:=OrdinaryMenuCore.Padded.fixed (a:=CountSchedule.dim F) (r:=64) (h:=CountSchedule.batches F)
  F S.row S.col S.directory.name
abbrev file (G:CNF X):CNF (X⊕Fin S.directory.n):=OrdinaryMenuCore.Padded.host G S.signs
omit [DecidableEq X] in
theorem file_count (G:CNF X):Nat.card (Model (S.file G))=Nat.card (Model G):=OrdinaryMenuCore.Padded.value G S.signs
omit [DecidableEq X] in
theorem linear_at {G:CNF X} {cost C:ℕ} (h:LinearAt F G cost C S):CountSchedule.size (S.file G)≤C*(cost+1):=
  h S.directory.name
variable (deg:∀x,occurrences F x≤3) (wid:∀c∈F,c.length≤3)
  {P:Type} (A:P→Type) [∀p,CommRing (A p)] (G:CNF X) (eq_:incidences F=incidences G)

def lowFile:Bank F A:=fun _ q=>FinitePrecision.narrow (min_le_left _ _)
  (q.coordinate (LiteralMenu.value F G eq_ S.row S.col S.ports (CountSchedule.active F S.large).1
    (CountSchedule.fits F S.large S.vars S.ports deg wid) S.directory.name q.item))

theorem low_eq:S.lowFile deg wid A G eq_=menu F S.vars S.ports S.large deg wid A G:=by
  funext p q
  exact congrArg (fun v=>FinitePrecision.narrow (min_le_left q.width (Observations.power q.item)) (q.coordinate v))
    (LiteralMenu.value_eq F G eq_ S.row S.col S.ports (CountSchedule.active F S.large).1
      (CountSchedule.fits F S.large S.vars S.ports deg wid) S.directory.name q.item)
theorem shared (base:∀p,TruncatedProbeMenu.Base→+*A p):S.lowFile deg wid A G eq_=fun _ _=>0:=
  (S.low_eq deg wid A G eq_).trans (Masked.same F S.vars S.ports S.large deg wid A G base)
end Paper7.OrdinaryMenuThreshold.Masked.Named
#print axioms Paper7.OrdinaryMenuThreshold.Masked.Named.file_count
#print axioms Paper7.OrdinaryMenuThreshold.Masked.Named.linear_at
#print axioms Paper7.OrdinaryMenuThreshold.Masked.Named.low_eq
#print axioms Paper7.OrdinaryMenuThreshold.Masked.Named.shared
