import Paper7.OrdinaryMenuPermissionIncidences
import Paper7.GlobalParityHostBounds

/-! The signed Hamiltonian file has a single chronological incidence table
at each given size and multiplicity. Rows of old literals are stamped in
source order. The following implication rows use the physical next-member
routine proved independent of those signs. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.PermissionCloneChart
open DefinitionalCNF OrdinaryPermissions GlobalParityWeightedPositions GlobalParityClauseStamp
open GlobalParityFinalIncidences GlobalParityChronologicalNames GlobalParitySecondTargets
open CNFCloning GlobalParityHostTruthIdentity PermissionDiagonalOrder
open PermanentEncoding HCSwitch GlobalParityCompleteHost
open scoped Classical

def stamps (n : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | w::ws => List.range' n w :: stamps (n+w) ws

theorem number_row (l : Clause V) (n : ℕ) : (row n l).map Prod.fst=List.range' n l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih =>
    change n::(row (n+1) xs).map Prod.fst=List.range' n (xs.length+1)
    rw [ih,List.range'_succ]

theorem number_rows (F : CNF V) (n t : ℕ) :
    incidences ((tag List.length t F).map (fun z => row (n+z.1) z.2)) =
      stamps (n+t) (F.map List.length) := by
  induction F generalizing t with
  | nil => rfl
  | cons c F ih =>
    change (row (n+t) c).map Prod.fst :: incidences ((tag List.length (t+c.length) F).map _)=
      List.range' (n+t) c.length :: stamps (n+t+c.length) (F.map List.length)
    rw [number_row,ih,Nat.add_assoc]

theorem content_shape (F : CNF V) (n : ℕ) : incidences (content n F)=stamps n (F.map List.length) := by
  simpa only [content,Nat.add_zero] using number_rows F n 0

theorem sizes_eq {F G : CNF V} (same : incidences F=incidences G) : F.map List.length=G.map List.length := by
  simpa only [incidences,List.map_map,Function.comp_def,List.length_map] using congrArg (List.map List.length) same

variable {V : Type} [Fintype V] [DecidableEq V]

theorem spelling (F : CNF V) : rename Fin.val (indexed F)=
    content 0 (rename (fun _ : V => 0) F) ++ (List.ofFn (occ F)).flatten := by
  rw [GlobalParityFinalIncidences.indexed,composed]
  let f := fun x => (secondIds F x).val
  change rename f (GlobalParityOrderedOccurrence.body F (secondOrder F) (signs F) ++
    GlobalParityOrderedOccurrence.links F (secondOrder F)) = _
  rw [show rename f (GlobalParityOrderedOccurrence.body F (secondOrder F) (signs F) ++
    GlobalParityOrderedOccurrence.links F (secondOrder F)) =
    rename f (GlobalParityOrderedOccurrence.body F (secondOrder F) (signs F)) ++
    rename f (GlobalParityOrderedOccurrence.links F (secondOrder F)) from List.map_append]
  exact congrArg₂ List.append (body_ F (fun _ => 0)) (source_ F)

theorem index_shape {F G : CNF V} (same : incidences F=incidences G) :
    incidences (rename Fin.val (indexed F))=incidences (rename Fin.val (indexed G)) := by
  rw [spelling,spelling,PermissionIncidences.links same]
  unfold incidences
  simp only [List.map_append]
  apply congrArg (fun t => t ++ _)
  change incidences (content 0 (rename (fun _ : V => 0) F))=incidences (content 0 (rename (fun _ : V => 0) G))
  rw [content_shape,content_shape]
  apply congrArg (stamps 0)
  simpa only [rename,List.map_map,Function.comp_def,List.length_map] using sizes_eq same

omit [Fintype V] [DecidableEq V] in
theorem instance_free (F G : CNF V) (fs ft : Fintype V) (ds dt : DecidableEq V) (same : incidences F=incidences G) :
    incidences (rename Fin.val (@GlobalParityFinalIncidences.indexed V fs ds F)) =
      incidences (rename Fin.val (@GlobalParityFinalIncidences.indexed V ft dt G)) := by
  have ef : fs=ft := Subsingleton.elim _ _
  have ed : ds=dt := Subsingleton.elim _ _
  subst ft
  subst dt
  exact @index_shape V fs ds F G same

theorem pin_rows {I T : Type} [Fintype I] (o : I≃Fin b) (A : CNF T) (w : I→T) (want u v : I→Bool) :
    incidences (GlobalParityOrderedPermissions.body o A w want u) =
      incidences (GlobalParityOrderedPermissions.body o A w want v) := by
  simp [incidences,GlobalParityOrderedPermissions.body,GlobalParityOrderedPermissions.flatten_,
    List.map_flatten,List.map_ofFn,Function.comp_def,gates]

attribute [local irreducible] GlobalParityFinalIncidences.indexed GlobalParityHostTruthIdentity.F in
theorem literal (d w k : ℕ) (u v : Pin (Edge (loopless (d+1))) k → Bool) :
    total (base d w k u)=total (base d w k v) ∧
    incidences (rename Fin.val (form d w k u)) = incidences (rename Fin.val (form d w k v)) := by
  have raw : incidences (base d w k u)=incidences (base d w k v) := pin_rows ..
  refine ⟨PermissionIncidences.width (F:=base d w k u) (G:=base d w k v) raw,?_⟩
  unfold GlobalParityCompleteHost.form GlobalParityCompleteHost.encoded
  apply instance_free
  exact raw

end Paper7.OrdinaryMenuPublic.PermissionCloneChart
#print axioms Paper7.OrdinaryMenuPublic.PermissionCloneChart.index_shape
#print axioms Paper7.OrdinaryMenuPublic.PermissionCloneChart.literal
