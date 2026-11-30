import Paper7.FinitePrecisionWord
import Mathlib.Data.Fintype.EquivFin

/-! Dense, separable difference triangles. Every stage materializes all its
entries before the next stage reads them. The counter records arithmetic
subtractions, including all scalar coordinates of a tensor entry. -/

namespace Paper7.DenseNewton

open scoped BigOperators
open Paper7.FinitePrecision

structure Work (α : Type*) where
  value : α
  operations : ℕ

def Work.collect {n : ℕ} (f : Fin n → Work α) : Work (Vector α n) :=
  let a := Vector.ofFn f
  ⟨a.map Work.value, ∑ i : Fin n, (a[i]).operations⟩

@[simp] theorem Work.collect_get {n : ℕ} (f : Fin n → Work α) (i : Fin n) :
    (Work.collect f).value[i] = (f i).value := by simp [Work.collect]

@[simp] theorem Work.collect_operations {n : ℕ} (f : Fin n → Work α) :
    (Work.collect f).operations = ∑ i, (f i).operations := by simp [Work.collect]

@[reducible] def Table (R : Type*) : List ℕ → Type _
  | [] => R
  | n :: ns => Vector (Table R ns) n

@[reducible] def Point : List ℕ → Type
  | [] => Unit
  | n :: ns => Fin n × Point ns

def entry {R : Type*} : (ns : List ℕ) → Table R ns → Point ns → R
  | [], a, _ => a
  | n :: ns, a, i => entry ns ((show Vector (Table R ns) n from a)[i.1]) i.2

def sample {R : Type*} : (ns : List ℕ) → (Point ns → Work R) → Work (Table R ns)
  | [], f => f ()
  | _ :: ns, f => Work.collect (fun j => sample ns (fun i => f (j, i)))

@[simp] theorem sample_entry (ns : List ℕ) (f : Point ns → Work R) (i : Point ns) :
    entry ns (sample ns f).value i = (f i).value := by
  induction ns with
  | nil => cases i; rfl
  | cons n ns ih =>
    change entry ns (Work.collect _).value[i.1] i.2 = _
    rw [Work.collect_get]
    exact ih _ _

theorem sample_operations (ns : List ℕ) (f : Point ns → Work R) (c : ℕ)
    (h : ∀ i, (f i).operations = c) : (sample ns f).operations = ns.prod * c := by
  induction ns with
  | nil => simpa [sample] using h ()
  | cons n ns ih =>
    simp only [sample, Work.collect_operations]
    have e (i : Fin n) := ih (fun j => f (i, j)) (fun j => h (i, j))
    simp [e, mul_assoc]

def subtract [Sub R] : (ns : List ℕ) → Table R ns → Table R ns → Work (Table R ns)
  | [], a, b => ⟨(show R from a)-(show R from b), 1⟩
  | n :: ns, a, b => Work.collect (fun i => subtract ns ((show Vector (Table R ns) n from a)[i]) ((show Vector (Table R ns) n from b)[i]))

@[simp] theorem subtract_entry [Sub R] (ns : List ℕ) (a b : Table R ns) (i : Point ns) :
    entry ns (subtract ns a b).value i = entry ns a i - entry ns b i := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change entry ns (Work.collect _).value[i.1] i.2 = _
    rw [Work.collect_get]
    exact ih _ _ _

@[simp] theorem subtract_operations [Sub R] (ns : List ℕ) (a b : Table R ns) :
    (subtract ns a b).operations = ns.prod := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [subtract, ih]

def triangle [Sub R] (ns : List ℕ) : (n : ℕ) → Vector (Table R ns) n → Work (Vector (Table R ns) n)
  | 0, _ => ⟨#v[], 0⟩
  | n+1, v =>
    let next := Work.collect (fun i : Fin n => subtract ns v[i.succ] v[i.castSucc])
    let rest := triangle ns n next.value
    ⟨Vector.ofFn (Fin.cases v[0] (fun j => rest.value[j])), next.operations + rest.operations⟩

theorem triangle_operations [Sub R] (ns : List ℕ) (n : ℕ) (v : Vector (Table R ns) n) :
    (triangle ns n v).operations = n.choose 2 * ns.prod := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    simp only [triangle, Work.collect_operations, subtract_operations, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.choose_succ_succ', Nat.choose_one_right]
    rw [Nat.add_mul]
    rfl

theorem triangle_entry [AddCommGroup R] (ns : List ℕ) (n : ℕ)
    (v : Vector (Table R ns) n) (f : ℕ → R) (u : Point ns)
    (h : ∀ j : Fin n, entry ns v[j] u = f j) (k : Fin n) :
    entry ns (triangle ns n v).value[k] u = (fwdDiff (1 : ℕ))^[k.val] f 0 := by
  induction n generalizing f with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa [triangle] using h 0
    · let next := Work.collect (fun i : Fin n => subtract ns v[i.succ] v[i.castSucc])
      have hs (i : Fin n) : entry ns next.value[i] u = fwdDiff (1 : ℕ) f i := by
        simp only [next, Work.collect_get, subtract_entry, h]
        rfl
      have result := ih next.value (fwdDiff (1 : ℕ) f) hs j
      simpa [triangle, next, Function.iterate_succ_apply] using result

end Paper7.DenseNewton

#print axioms Paper7.DenseNewton.triangle_entry
#print axioms Paper7.DenseNewton.triangle_operations
