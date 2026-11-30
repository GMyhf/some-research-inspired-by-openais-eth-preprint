import Paper7.GlobalParityHostBounds
import Paper7.AlgebraPhysicalCells

/-! Count literal incidences of the actually printed first clone, sign
blocks and second clone. Both chronological orders are used as given;
only the incidence counts are invariant under a change of order. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedMass
open DefinitionalCNF OrdinaryPermissions CNFCloning OccurrenceCycle
open GlobalParityChronologicalNames GlobalParityOrderedPermissions
open GlobalParityCompleteHost GlobalParityHostTruthIdentity
open PermanentEncoding HCSwitch HCPermissions PhysicalCells
open scoped Classical BigOperators

theorem append_ {X : Type} (F G : CNF X) :
    lengthSum (F++G)=lengthSum F+lengthSum G := by simp [lengthSum]

theorem renamed {X Y : Type} (f : X→Y) (F : CNF X) : lengthSum (rename f F)=lengthSum F := by
  simp [lengthSum,rename,List.map_map,Function.comp_def]

theorem block_sum {X I : Type} [Fintype I] {l : ℕ} (order : I≃Fin l) (f : I→CNF X) :
    lengthSum (flatten_ order f)=∑i,lengthSum (f i) := by
  have flatten (xs : List (CNF X)) : lengthSum xs.flatten=(xs.map lengthSum).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.flatten_cons,append_,List.map_cons,List.sum_cons,ih]
  rw [flatten_,flatten,List.map_ofFn,List.sum_ofFn]
  exact Equiv.sum_comp order.symm (fun i=>lengthSum (f i))

theorem first_size {X : Type} [Fintype X] (A : CNF X) (o : GlobalParityCloneOrders.Order A) :
    lengthSum (GlobalParityCloneOrders.formula A o)=lengthSum (CNFCloning.encode A) := by
  rw [←GlobalParityCloneOrders.source_order]
  unfold GlobalParityCloneOrders.formula
  rw [append_,append_]
  congr 1
  · simp only [GlobalParityCloneOrders.body,lengthSum,List.map_ofFn,Function.comp_def,List.length_ofFn]
  · simp only [GlobalParityCloneOrders.implications,lengthSum,List.map_ofFn,Function.comp_def,
      List.length_cons,List.length_nil]

theorem pin_size {X I : Type} [Fintype I] {n : ℕ} (order : I≃Fin n)
    (F : CNF X) (pick : I→X) (w s : I→Bool) :
    lengthSum (GlobalParityOrderedPermissions.body order F pick w s)=lengthSum F+3*Fintype.card I := by
  rw [GlobalParityOrderedPermissions.body,append_,renamed,block_sum]
  simp [lengthSum,gates,Nat.mul_comm]

theorem second_size {X : Type} [Fintype X] (F : CNF X) (o : GlobalParityOrderedOccurrence.Order F)
    (s : FixedClause.Signs F) : lengthSum (GlobalParityOrderedOccurrence.formula F o s)≤3*lengthSum F := by
  calc
    _=lengthSum (GlobalParityOrderedOccurrence.formula F (GlobalParityOrderedOccurrence.old F) s) := by
      unfold GlobalParityOrderedOccurrence.formula
      rw [append_,append_]
      congr 1
      · simp only [GlobalParityOrderedOccurrence.body,lengthSum,List.map_ofFn,Function.comp_def,List.length_ofFn]
      · unfold GlobalParityOrderedOccurrence.links
        rw [block_sum,block_sum]
    _≤_ := by rw [GlobalParityOrderedOccurrence.source_order];exact PhysicalCells.painted_size F s

theorem indexed_size {X : Type} [Fintype X] [DecidableEq X] (F : CNF X) :
    lengthSum (GlobalParityFinalIncidences.indexed F) ≤ 3*lengthSum F := by
  rw [GlobalParityFinalIncidences.indexed,renamed]
  exact second_size F (secondOrder F) (GlobalParitySecondTargets.signs F)

theorem input_size (d k : ℕ) (s : Pin (Edge (loopless (d+1))) k→Bool) :
    lengthSum (base d (GlobalParitySignedModels.w d) k s)=
      lengthSum (template (K:=k) (loopless (d+1)) 0) := by
  let H:=GlobalParityHostTruthIdentity.F d (GlobalParitySignedModels.w d)
  let O:=firstOrder H (id_ d (GlobalParitySignedModels.w d))
  let u:=GlobalParitySignedHost.marked H d k (picked d (GlobalParitySignedModels.w d) k)
  change lengthSum (GlobalParityOrderedPermissions.body _ (GlobalParityCloneOrders.formula H O) u wanted s)=
    lengthSum (add (CNFCloning.encode H) u wanted _)
  rw [pin_size,first_size,pin_cost]
  
theorem on_raw {V : Type} [Fintype V] [DecidableEq V] (A : CNF V) (names : V≃Fin t)
    (d k : ℕ) (pick : Pin (Edge (loopless (d+1))) k→V) (s : Pin (Edge (loopless (d+1))) k→Bool) :
    lengthSum (encoded A names d k pick s)≤3*lengthSum (GlobalParitySignedHost.raw A names d k pick s) :=
  indexed_size (GlobalParitySignedHost.raw A names d k pick s)

attribute [local irreducible] GlobalParityHostTruthIdentity.F GlobalParitySignedHost.raw encoded in
theorem on_form (d w k : ℕ) (s : Pin (Edge (loopless (d+1))) k→Bool) :
    lengthSum (form d w k s)≤3*lengthSum (base d w k s) :=
  on_raw (GlobalParityHostTruthIdentity.F d w) (id_ d w) d k (picked d w k) s

theorem doubled_template {N : ℕ} (r : Fin N) (k : ℕ) :
    2*(3*lengthSum (template (K:=k) (loopless N) r))=
      6*lengthSum (HamiltonianPorts.formula (loopless N) r)+18*(PhysicalCells.M (N:=N)+PhysicalCells.P (N:=N) (K:=k)) := by
  unfold template
  rw [occurrences_raw,pin_dimension]
  dsimp only [PhysicalCells.M]
  ring

attribute [local irreducible] form base HamiltonianPorts.formula HCPermissions.template in
theorem physical (d k : ℕ) (s : Pin (Edge (loopless (d+1))) k→Bool) :
    2*lengthSum (form d (GlobalParitySignedModels.w d) k s) ≤
      6*lengthSum (HamiltonianPorts.formula (loopless (d+1)) 0)+18*(PhysicalCells.M (N:=d+1)+PhysicalCells.P (N:=d+1) (K:=k)) :=
  (Nat.mul_le_mul_left 2 (on_form d (GlobalParitySignedModels.w d) k s)).trans_eq
    ((congrArg (fun z : ℕ=>2*(3*z)) (input_size d k s)).trans (doubled_template (0:Fin (d+1)) k))

end Paper7.OrdinaryMenuPublic.OrderedMass
#print axioms Paper7.OrdinaryMenuPublic.OrderedMass.physical
