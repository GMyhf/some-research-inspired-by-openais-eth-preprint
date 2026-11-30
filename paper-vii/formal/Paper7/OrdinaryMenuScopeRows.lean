import Paper7.AlgebraPermissionFormula
import Paper7.OrdinaryMenuPublicRank

/-! An ordered finite table records the number of rows, each row width and
each variable in its original position. Its list of rows determines all
of these dependent index types and their numerical orders. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.SameDirectory
open DefinitionalCNF OrdinaryPermissions OrdinaryMenuPublic
open scoped Classical BigOperators

structure Rows (X : Type) where
  m : ℕ
  width : Fin m → ℕ
  value : (c : Fin m) → Fin (width c) → X

def Rows.render {X : Type} (t : Rows X) : List (List X) := List.ofFn (fun i => List.ofFn (t.value i))

theorem Rows.unique {X : Type} : Function.Injective (Rows.render (X:=X)) := by
  rintro ⟨m,a,v⟩ ⟨n,b,w⟩ same
  have size_ : m=n := by simpa only [Rows.render,List.length_ofFn] using congrArg List.length same
  subst n
  have rows : (fun i : Fin m => List.ofFn (v i))=(fun i : Fin m => List.ofFn (w i)) := List.ofFn_injective same
  have widths : a=b := funext (fun i => by simpa only [List.length_ofFn] using congrArg List.length (congrFun rows i))
  subst b
  have values : v=w := funext (fun i => List.ofFn_injective (congrFun rows i))
  subst w
  rfl

def Rows.ofForm {X : Type} (F : CNF X) : Rows X :=
  ⟨F.length,fun c => F[c].length,fun c j => F[c][j].1⟩

theorem Rows.frm {X : Type} (F : CNF X) : (Rows.ofForm F).render=incidences F := by
  unfold Rows.render Rows.ofForm
  calc
    _ = List.ofFn (fun c : Fin F.length => F[c].map Prod.fst) := by
      apply congrArg List.ofFn
      exact funext (fun c => List.ofFn_getElem_eq_map (F[c]) Prod.fst)
    _ = _ := List.ofFn_getElem_eq_map F (List.map Prod.fst)

def Rows.order {X : Type} (t : Rows X) : Order ((c : Fin t.m) × Fin (t.width c)) :=
  (Order.fin t.m).sig (fun c => Order.fin (t.width c))

end Paper7.OrdinaryMenuCore.SameDirectory
#print axioms Paper7.OrdinaryMenuCore.SameDirectory.Rows.unique
#print axioms Paper7.OrdinaryMenuCore.SameDirectory.Rows.frm
