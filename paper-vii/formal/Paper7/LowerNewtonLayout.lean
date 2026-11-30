import Paper7.LowerNewtonEnumeration
import Mathlib.Data.List.NodupEquivFin

/-! Reindex the emitted DFS rows by their positions. The Pascal bank is sized
by an actual maximum over coordinates of the emitted rows. Lower closure
bounds this maximum by the number of emitted nodes. -/

namespace Paper7.LowerNewton.Enumeration

open Paper7.FinitePrecision
open scoped BigOperators
variable {cap : Fin r → ℕ}

def height : List (ClosedBox cap) → ℕ
  | [] => 0
  | x::xs => max (Finset.univ.sup (fun i => (x i).val)) (height xs)

theorem height_le (xs : List (ClosedBox cap)) (n : ℕ) :
    height xs ≤ n ↔ ∀ x∈xs, ∀ i, (x i).val≤n := by
  induction xs with
  | nil => simp [height]
  | cons x xs ih => simp [height,Finset.sup_le_iff,ih]

theorem reaches (xs : List (ClosedBox cap)) {x : ClosedBox cap} (h : x∈xs) (i : Fin r) :
    (x i).val≤height xs := (height_le xs _).mp le_rfl x h i

def pack (xs : List (ClosedBox cap)) : Vector (Node r (height xs)) xs.length :=
  Vector.ofFn fun j i => ⟨(xs[j] i).val, Nat.lt_succ_of_le (reaches xs (List.getElem_mem j.isLt) i)⟩

def restore (cap : Fin r → ℕ) (x : Node r D) : ClosedBox cap :=
  fun i => ⟨min (x i).val (cap i), Nat.lt_succ_of_le (min_le_right _ _)⟩

@[simp] theorem pack_val (xs : List (ClosedBox cap)) (j : Fin xs.length) (i : Fin r) :
    ((pack xs)[j] i).val = (xs[j] i).val := by simp [pack]

@[simp] theorem restore_pack (xs : List (ClosedBox cap)) (j : Fin xs.length) :
    restore cap (pack xs)[j] = xs[j] := by
  funext i
  apply Fin.ext
  change min (((pack xs)[j] i).val) (cap i) = _
  rw [pack_val xs j i,Nat.min_eq_left (Nat.le_of_lt_succ (xs[j] i).isLt)]

theorem layout_order (xs : List (ClosedBox cap)) (h : xs.Pairwise Earlier) : Ordered (pack xs) := by
  intro i j comparable
  by_contra! reverse
  have bad := (List.pairwise_iff_getElem.mp h) j.val i.val j.isLt i.isLt reverse
  exact bad fun t => by
    change (xs[i] t).val ≤ (xs[j] t).val
    rw [← pack_val,← pack_val]
    exact comparable t

theorem distinct (xs : List (ClosedBox cap)) (h : xs.Pairwise Earlier) : xs.Nodup :=
  h.imp fun {a b} bad same => bad (by subst b; intro i; rfl)

def equivalence (xs : List (ClosedBox cap)) (h : xs.Pairwise Earlier) :
    Fin xs.length ≃ {x : ClosedBox cap // x∈xs} := (distinct xs h).getEquiv xs

def Downward (xs : List (ClosedBox cap)) : Prop :=
  ∀ x∈xs, ∀ y : ClosedBox cap, (∀i,y i≤x i) → y∈xs

def axis (i : Fin r) (x : Fin (cap i+1)) : ClosedBox cap :=
  Function.update (fun _ => 0) i x

theorem actual_height (xs : List (ClosedBox cap)) (ord : xs.Pairwise Earlier) (closed : Downward xs) :
    height xs ≤ xs.length := by
  rw [height_le]
  intro x hx i
  let v (j : Fin ((x i).val+1)) : Fin (cap i+1) := ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) (x i).isLt⟩
  have included (j : Fin ((x i).val+1)) : axis i (v j) ∈ xs := by
    apply closed x hx
    intro k
    by_cases eq : k=i
    · subst k
      simpa [axis,v] using Nat.le_of_lt_succ j.isLt
    · simp [axis,Function.update_of_ne eq]
  let code (j : Fin ((x i).val+1)) := (equivalence xs ord).symm ⟨axis i (v j),included j⟩
  have inj : Function.Injective code := by
    intro j k eq
    have same := (equivalence xs ord).symm.injective eq
    have atI := congrArg (fun z => (z.val i).val) same
    apply Fin.ext
    simpa [axis,v] using atI
  have h := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fin] at h
  omega

def table [CommRing R] (xs : List (ClosedBox cap)) (f : ClosedBox cap → Vector R m) :
    Result R xs.length m := run (pack xs) (fun x => f (restore cap x))

theorem table_cost [CommRing R] (xs : List (ClosedBox cap)) (f : ClosedBox cap → Vector R m) :
    let q := table xs f
    q.acquisitions=xs.length ∧ q.pascalAdditions=(height xs)^2 ∧
      q.substitutionOps=xs.length.choose 2*(r+2*m) := by
  simpa [table,pow_two] using original_cost (pack xs) (fun x => f (restore cap x))

theorem table_value [CommRing R] (xs : List (ClosedBox cap)) (ord : xs.Pairwise Earlier)
    (f : ClosedBox cap → Vector R m) (c : ℕ → Fin m → R)
    (expansion : ∀ i : Fin xs.length, ∀ t, (f xs[i])[t] =
      ∑ j : Fin xs.length, (∏ h, ((xs[i] h).val.choose (xs[j] h).val:R))*c j.val t)
    (i : Fin xs.length) (t : Fin m) : (table xs f).output[i][t]=c i.val t := by
  apply original (pack xs) (layout_order xs ord) _ c _ i t
  intro j o
  rw [restore_pack xs j,expansion]
  simp [basis,pack]

end Paper7.LowerNewton.Enumeration

#print axioms Paper7.LowerNewton.Enumeration.actual_height
#print axioms Paper7.LowerNewton.Enumeration.table_value
#print axioms Paper7.LowerNewton.Enumeration.table_cost
