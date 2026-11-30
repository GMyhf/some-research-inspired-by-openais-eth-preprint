import Paper7.DNNFOriginalBitSourceCompiler
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn

/-! Sparse canonical bag coordinates. Each new raw identifier flows into a
sorted register bank, coalescing equal names. Only actually occurring words
enter this computation, even when the declared name space is much larger. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile OrdinaryFile.Writer BitStream WordSimulation
variable {V : Type} {m : ℕ}

def before (e : V ≃ Fin m) (x y : V) := e x < e y

def insert (e : V ≃ Fin m) (x : V) : List V → List V
  | [] => [x]
  | y::ys => if e x<e y then x::y::ys else if e y<e x then y::insert e x ys else y::ys

def sort (e : V ≃ Fin m) : List V→List V
  | [] => []
  | x::xs => insert e x (sort e xs)

theorem insert_member (e : V ≃ Fin m) (u x : V) (ys : List V) :
    u∈insert e x ys ↔ u=x ∨ u∈ys := by
  induction ys with
  | nil => simp [insert]
  | cons y ys ih =>
    by_cases l : e x < e y
    · simp [insert,l]
    by_cases r : e y < e x
    · simp [insert,l,r,ih,or_left_comm]
    have eq : x=y := e.injective (le_antisymm (le_of_not_gt r) (le_of_not_gt l))
    simp [insert,eq]

theorem sort_member (e : V ≃ Fin m) (u : V) (xs : List V) : u∈sort e xs ↔ u∈xs := by
  induction xs with | nil => rfl | cons x xs ih => simp [sort,insert_member,ih]

theorem insert_sorted (e : V ≃ Fin m) (x : V) (ys : List V) (ok : ys.Pairwise (before e)) :
    (insert e x ys).Pairwise (before e) := by
  induction ys with
  | nil => simp [insert]
  | cons y ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ok
    by_cases l : e x < e y
    · simp only [insert,if_pos l,List.pairwise_cons,List.mem_cons,forall_eq_or_imp]
      exact ⟨⟨l,fun z hz => l.trans (first z hz)⟩,first,rest⟩
    by_cases r : e y < e x
    · rw [insert,if_neg l,if_pos r,List.pairwise_cons]
      refine ⟨?_,ih rest⟩
      intro z hz
      rcases (insert_member e z x ys).mp hz with rfl | orig
      · exact r
      · exact first z orig
    · simpa [insert,l,r] using ok

theorem sort_sorted (e : V ≃ Fin m) (xs : List V) : (sort e xs).Pairwise (before e) := by
  induction xs with | nil => exact .nil | cons x xs ih => exact insert_sorted e x _ ih

theorem listing_ordered [DecidableEq V] (e : V ≃ Fin m) (s : Finset V) :
    (Coordinates.listing e s).values.Pairwise (before e) := by
  rw [Coordinates.listing,(Coordinates.filter_spec ..).1]
  apply List.Pairwise.filter
  apply List.pairwise_ofFn.mpr
  intro i j lt
  simpa [before] using lt

theorem sort_listing [DecidableEq V] (e : V ≃ Fin m) (xs : List V) :
    sort e xs = (Coordinates.listing e xs.toFinset).values := by
  letI : IsAntisymm V (before e) := ⟨fun _ _ l r => (lt_asymm l r).elim⟩
  letI : IsIrrefl V (before e) := ⟨fun x => lt_irrefl (e x)⟩
  apply List.Sorted.eq_of_mem_iff (sort_sorted _ _) (listing_ordered _ _)
  intro x
  simp [sort_member,Coordinates.list_mem]

def feed (e : V ≃ Fin m) (incoming : Option V) (xs : List V) : List V :=
  match incoming with | none => xs | some x => insert e x xs

def splitCell (e : V ≃ Fin m) : Option V → Option V → Option V × Option V
  | none,old => (old,none)
  | some x,none => (some x,none)
  | some x,some y =>
    if e x<e y then (some x,some y) else if e y<e x then (some y,some x) else (some y,none)

theorem insert_front (e : V ≃ Fin m) (y : V) (ys : List V) (lt : ∀ z∈ys,e y<e z) :
    insert e y ys = y::ys := by
  cases ys with
  | nil => rfl
  | cons z zs => simp [insert,lt z List.mem_cons_self]

theorem split_head (e : V ≃ Fin m) (incoming : Option V) (xs : List V) :
    (feed e incoming xs).head? = (splitCell e incoming xs.head?).1 := by
  cases incoming with
  | none => rfl
  | some x =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      by_cases l : e x<e y <;> by_cases r : e y<e x <;> simp [feed,insert,splitCell,l,r]

theorem split_tail (e : V ≃ Fin m) (incoming : Option V) (xs : List V) (sorted : xs.Pairwise (before e)) :
    (feed e incoming xs).tail = feed e (splitCell e incoming xs.head?).2 xs.tail := by
  cases incoming with
  | none => rfl
  | some x =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      by_cases l : e x<e y
      · simp [feed,insert,splitCell,l,insert_front e y ys (List.pairwise_cons.mp sorted).1]
      · by_cases r : e y<e x <;> simp [feed,insert,splitCell,l,r]

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.sort_listing
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.split_tail
