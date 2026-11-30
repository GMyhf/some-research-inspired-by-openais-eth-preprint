import Paper7.LowerNewtonPascal

/-! Forward substitution on one shared lower-set sample file. At a pair
of nodes the kernel is gathered once and used by every output coordinate. -/

namespace Paper7.LowerNewton

open Paper7.DenseNewton
open scoped BigOperators

def rowSub [Sub R] [Mul R] (w : R) (old z : Vector R m) : Work (Vector R m) :=
  Work.collect fun i => ⟨z[i]-w*old[i], 2⟩

theorem rowSub_cost [Sub R] [Mul R] (w : R) (old z : Vector R m) :
    (rowSub w old z).operations=2*m := by simp [rowSub, Nat.mul_comm]

def subtractPrefix [Sub R] [Mul R] (weights : ℕ → Work R) (older : ℕ → Vector R m)
    (z : Vector R m) : ℕ → Work (Vector R m)
  | 0 => ⟨z, 0⟩
  | j+1 =>
    let acc := subtractPrefix weights older z j
    let w := weights j
    let row := rowSub w.value (older j) acc.value
    ⟨row.value, acc.operations+w.operations+row.operations⟩

theorem prefix_value [Ring R] (weights : ℕ → Work R) (older : ℕ → Vector R m)
    (z : Vector R m) (k : ℕ) (t : Fin m) :
    (subtractPrefix weights older z k).value[t] =
      z[t] - ∑ j ∈ Finset.range k, (weights j).value*(older j)[t] := by
  induction k with
  | zero => simp [subtractPrefix]
  | succ k ih =>
    simp only [subtractPrefix, rowSub, Work.collect_get, ih, Finset.sum_range_succ]
    abel

theorem prefix_cost [Sub R] [Mul R] (weights : ℕ → Work R) (older : ℕ → Vector R m)
    (z : Vector R m) (k b : ℕ) (h : ∀ j<k, (weights j).operations=b) :
    (subtractPrefix weights older z k).operations=k*(b+2*m) := by
  induction k with
  | zero => simp [subtractPrefix]
  | succ k ih =>
    rw [subtractPrefix, rowSub_cost, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self _)]
    ring

def getRow [Zero R] (v : Vector (Vector R m) k) (j : ℕ) : Vector R m :=
  if h : j<k then v[j] else Vector.replicate _ 0

def solve [Ring R] (kernel : ℕ → ℕ → Work R) (data : ℕ → Vector R m) :
    (k : ℕ) → Work (Vector (Vector R m) k)
  | 0 => ⟨#v[], 0⟩
  | k+1 =>
    let old := solve kernel data k
    let row := subtractPrefix (kernel k) (getRow old.value) (data k) k
    ⟨old.value.push row.value, old.operations+row.operations⟩

theorem solve_value [Ring R] (kernel : ℕ → ℕ → Work R) (data : ℕ → Vector R m)
    (desired : ℕ → Fin m → R) (k : ℕ)
    (h : ∀ i<k, ∀ t, (data i)[t] =
      desired i t + ∑ j ∈ Finset.range i, (kernel i j).value * desired j t)
    (i : Fin k) (t : Fin m) : (solve kernel data k).value[i][t]=desired i.val t := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    have before (j : Fin k) := ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) j
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change ((solve kernel data k).value.push
        (subtractPrefix (kernel k) (getRow (solve kernel data k).value) (data k) k).value)[k][t] = desired k t
      rw [Vector.getElem_push_eq, prefix_value, h k (Nat.lt_succ_self _)]
      have same : (∑ j ∈ Finset.range k, (kernel k j).value *
          (getRow (solve kernel data k).value j)[t]) =
          ∑ j ∈ Finset.range k, (kernel k j).value*desired j t := by
        apply Finset.sum_congr rfl
        intro j hj
        have bound := Finset.mem_range.mp hj
        simp only [getRow, dif_pos bound]
        rw [show (solve kernel data k).value[j][t]=desired j t from before ⟨j,bound⟩]
      rw [same]
      abel
    · simpa [solve, Vector.getElem_push] using before j

theorem solve_cost [Ring R] (kernel : ℕ → ℕ → Work R) (data : ℕ → Vector R m)
    (k b : ℕ) (h : ∀ i < k, ∀ j < i, (kernel i j).operations=b) :
    (solve kernel data k).operations=k.choose 2*(b+2*m) := by
  induction k with
  | zero => simp [solve]
  | succ k ih =>
    simp only [solve, prefix_cost _ _ _ k b (h k (Nat.lt_succ_self _)),
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), Nat.choose_succ_succ', Nat.choose_one_right]
    ring

end Paper7.LowerNewton

#print axioms Paper7.LowerNewton.solve_value
#print axioms Paper7.LowerNewton.solve_cost
