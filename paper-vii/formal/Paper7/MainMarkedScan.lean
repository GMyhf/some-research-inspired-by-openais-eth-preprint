import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! The two measurement scans. Each group has an explicit exhaustive row order.
The search does not inspect the fixed-bit predicate. The second pass computes a
sum only on matching, eligible rows, charging every row it reads. -/

namespace Paper7.MainScan
open scoped BigOperators

structure Enumeration (X : Type) where
  rows : List X
  nodup : rows.Nodup
  complete : ∀ x, x∈rows

variable {X A : Type}

def search (p : X→Bool) : List X→Option X × ℕ
  | [] => (none,0)
  | u::xs => if p u then (some u,1) else
      let tail := search p xs
      (tail.1,tail.2+1)

theorem search_result (p : X→Bool) (xs : List X) : (search p xs).1=xs.find? p := by
  induction xs with
  | nil => rfl
  | cons u xs ih => by_cases h : p u <;> simp [search,h,ih]

theorem search_cost (p : X→Bool) (xs : List X) : (search p xs).2≤xs.length := by
  induction xs with
  | nil => rfl
  | cons u xs ih => by_cases h : p u <;> simp [search,h]; omega

def accumulate [AddMonoid A] (p : X→Bool) (f : X→A) : List X→A×ℕ
  | [] => (0,0)
  | u::xs =>
      let tail := accumulate p f xs
      (if p u then f u+tail.1 else tail.1,tail.2+1)

theorem accumulate_cost [AddMonoid A] (p : X→Bool) (f : X→A) (xs : List X) :
    (accumulate p f xs).2=xs.length := by
  induction xs with
  | nil => rfl
  | cons u xs ih => simp [accumulate,ih]

theorem accumulate_value [AddCommMonoid A] [DecidableEq X] (p : X→Bool) (f : X→A)
    (xs : List X) (h : xs.Nodup) :
    (accumulate p f xs).1=∑ u∈xs.toFinset.filter (fun x => p x), f u := by
  induction xs with
  | nil => simp [accumulate]
  | cons u xs ih =>
    obtain ⟨hu,hn⟩ := List.nodup_cons.mp h
    by_cases hp : p u <;> simp [accumulate,hp,Finset.filter_insert,hu,ih hn]

theorem rows_all [Fintype X] [DecidableEq X] (e : Enumeration X) : e.rows.toFinset=Finset.univ := by
  ext x
  simp [e.complete]

theorem rows_length [Fintype X] [DecidableEq X] (e : Enumeration X) : e.rows.length=Fintype.card X := by
  simp only [←List.toFinset_card_of_nodup e.nodup,rows_all,Finset.card_univ]

variable {G : Type} [Fintype G] [DecidableEq G] {W M : G→Type}
variable [∀ g, Fintype (W g)] [∀ g, DecidableEq (W g)]
variable [∀ g, Fintype (M g)] [∀ g, DecidableEq (M g)] [CommSemiring A]

abbrev Words (W : G→Type) := (g:G)→W g

def first (order : ∀g, Enumeration (W g)) (mu : ∀g, W g→M g) (y : Words M) (g : G) :=
  search (fun u => decide (mu g u=y g)) (order g).rows

def selected (mu : ∀g, W g→M g) (allowed : ∀g, Finset (W g)) (y : Words M) (g : G) :=
  (allowed g).filter (fun u => mu g u=y g)

def second (order : ∀g, Enumeration (W g)) (mu : ∀g, W g→M g) (allowed : ∀g, Finset (W g))
    (f : G→Words W→A) (y : Words M) (rep : Words W) (g : G) :=
  accumulate (fun u => decide (mu g u=y g ∧ u∈allowed g))
    (fun u => f g (Function.update rep g u)) (order g).rows

def tupleScan (order : ∀g, Enumeration (W g)) (mu : ∀g, W g→M g) (allowed : ∀g, Finset (W g))
    (f : G→Words W→A) (y : Words M) : A×ℕ :=
  let a := first order mu y
  let cost := ∑ g, (a g).2
  if h : ∀g, (a g).1.isSome then
    let rep g := (a g).1.get (h g)
    let b := second order mu allowed f y rep
    (∏ g, (b g).1,cost+∑ g, (b g).2)
  else (0,cost)

def Stable (mu : ∀g, W g→M g) (f : G→Words W→A) : Prop :=
  ∀ g x x', x g=x' g → (∀h,mu h (x h)=mu h (x' h)) → f g x=f g x'

omit [∀ g, Fintype (W g)] [∀ g, DecidableEq (W g)] [∀ g, Fintype (M g)] [DecidableEq G] [Fintype G] in
theorem representative (order : ∀g, Enumeration (W g)) (mu : ∀g, W g→M g) (y : Words M) (g : G)
    (h : (first order mu y g).1.isSome) : mu g ((first order mu y g).1.get h) = y g := by
  have hr : (order g).rows.find? (fun u => decide (mu g u=y g))=some ((first order mu y g).1.get h) :=
    (search_result (fun u => decide (mu g u=y g)) (order g).rows).symm.trans (Option.some_get h).symm
  exact of_decide_eq_true (List.find?_some (p := fun u => decide (mu g u=y g)) hr)

omit [∀ g, Fintype (M g)] in
theorem tuple_value (order : ∀g, Enumeration (W g)) (mu : ∀g, W g→M g) (allowed : ∀g, Finset (W g))
    (f : G→Words W→A) (stable : Stable mu f) (y : Words M) :
    (tupleScan order mu allowed f y).1 =
      ∑ x∈Fintype.piFinset (selected mu allowed y), ∏ g, f g x := by
  classical
  unfold tupleScan
  dsimp only
  split
  · rename_i all
    let rep : Words W := fun g => (first order mu y g).1.get (all g)
    have hr g := representative order mu y g (all g)
    have localValue (g:G) : (second order mu allowed f y rep g).1 =
        ∑ u∈selected mu allowed y g, f g (Function.update rep g u) := by
      rw [second,accumulate_value _ _ _ (order g).nodup,rows_all]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp [selected,and_comm]
    change (∏ g, (second order mu allowed f y rep g).1)=_
    simp_rw [localValue]
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hm (g:G) : mu g (x g)=y g := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx g)).2
    apply Finset.prod_congr rfl
    intro g _
    apply stable g _ _ (Function.update_self ..)
    intro k
    by_cases eq : k=g
    · subst k; rw [Function.update_self]
    · rw [Function.update_of_ne eq,hm,hr]
  · rename_i missing
    have empty : Fintype.piFinset (selected mu allowed y)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply missing
      intro g
      have hm := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx g)).2
      rw [first,search_result,List.find?_isSome]
      exact ⟨x g,(order g).complete _,by simpa using hm⟩
    simp [empty]

omit [∀ g, Fintype (M g)] in
theorem tuple_cost (order : ∀g, Enumeration (W g)) (mu : ∀g, W g→M g) (allowed : ∀g, Finset (W g))
    (f : G→Words W→A) (y : Words M) :
    (tupleScan order mu allowed f y).2≤2*∑ g, Fintype.card (W g) := by
  have h (g:G) : (first order mu y g).2≤Fintype.card (W g) :=
    (search_cost _ _).trans_eq (rows_length (order g))
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun g _ => h g)
  unfold tupleScan
  dsimp only
  split
  · simp only [second,accumulate_cost,rows_length]
    omega
  · omega

theorem scan_value (order : ∀g, Enumeration (W g)) (mu : ∀g, W g→M g) (allowed : ∀g, Finset (W g))
    (f : G→Words W→A) (stable : Stable mu f) :
    ∑ y, (tupleScan order mu allowed f y).1 =
      ∑ x∈Fintype.piFinset allowed, ∏ g, f g x := by
  classical
  let tag (x : Words W) : Words M := fun g => mu g (x g)
  have eq (y : Words M) : Fintype.piFinset (selected mu allowed y) =
      (Fintype.piFinset allowed).filter (fun x => tag x=y) := by
    ext x
    simp [selected,Fintype.mem_piFinset,tag,funext_iff,forall_and]
  simp_rw [tuple_value order mu allowed f stable,eq]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

theorem scan_cost (order : ∀g, Enumeration (W g)) (mu : ∀g, W g→M g) (allowed : ∀g, Finset (W g))
    (f : G→Words W→A) :
    ∑ y, (tupleScan order mu allowed f y).2≤
      Fintype.card (Words M)*(2*∑ g, Fintype.card (W g)) := by
  calc
    _ ≤ ∑ _y : Words M, 2*∑ g, Fintype.card (W g) :=
      Finset.sum_le_sum (fun y _ => tuple_cost order mu allowed f y)
    _ = _ := by simp

end Paper7.MainScan

#print axioms Paper7.MainScan.scan_value
#print axioms Paper7.MainScan.scan_cost
