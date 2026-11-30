import Paper7.NewtonDenseTriangle
import Mathlib.Algebra.BigOperators.Fin

/-! A square Pascal table with all entries at the requested word width. The
modular addition at each noninitial column is counted when the row is built. -/

namespace Paper7.LowerNewton

open Paper7.DenseNewton

def initial [Zero R] [One R] (D : ℕ) : Vector R (D+1) :=
  Vector.ofFn (Fin.cases 1 (fun _ => 0))

def advance [One R] [Add R] (D : ℕ) (row : Vector R (D+1)) : Work (Vector R (D+1)) :=
  Work.collect (Fin.cases ⟨1, 0⟩ (fun j => ⟨row[j.castSucc]+row[j.succ], 1⟩))

theorem advance_cost [One R] [Add R] (D : ℕ) (v : Vector R (D+1)) :
    (advance D v).operations = D := by
  simp [advance, Fin.sum_univ_succ]

structure Pascal (R : Type*) (D n : ℕ) where
  rows : Vector (Vector R (D+1)) (n+1)
  additions : ℕ

def pascal [AddMonoidWithOne R] (D : ℕ) : (n : ℕ) → Pascal R D n
  | 0 => ⟨#v[initial D], 0⟩
  | n+1 =>
    let old := pascal D n
    let row := advance D old.rows[n]
    ⟨old.rows.push row.value, old.additions+row.operations⟩

theorem pascal_value [AddMonoidWithOne R] (D n : ℕ) (a : Fin (n+1)) (b : Fin (D+1)) :
    (pascal D n : Pascal R D n).rows[a][b] = (a.val.choose b.val : R) := by
  induction n generalizing b with
  | zero =>
    have h : a=0 := Fin.ext (by have := a.isLt; omega)
    subst a
    refine Fin.cases ?_ (fun j => ?_) b
    · simp [pascal, initial]
    · simp [pascal, initial, Fin.val_succ]
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i => ?_) a
    · refine Fin.cases ?_ (fun j => ?_) b
      · simp [pascal, advance, Work.collect]
      · have left := ih (Fin.last n) j.castSucc
        have right := ih (Fin.last n) j.succ
        simpa [pascal, advance, Work.collect, Nat.choose_succ_succ] using congrArg₂ (·+·) left right
    · simpa [pascal, Vector.getElem_push] using ih i b

theorem pascal_cost [AddMonoidWithOne R] (D n : ℕ) :
    (pascal D n : Pascal R D n).additions=n*D := by
  induction n with
  | zero => simp [pascal]
  | succ n ih => simp [pascal, advance_cost, ih, Nat.succ_mul]

def gather [One R] [Mul R] : (r : ℕ) → (Fin r → R) → Work R
  | 0, _ => ⟨1, 0⟩
  | r+1, f =>
    let tail := gather r (fun i => f i.succ)
    ⟨f 0*tail.value, tail.operations+1⟩

theorem gather_cost [One R] [Mul R] (r : ℕ) (f : Fin r → R) :
    (gather r f).operations=r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [gather, ih]

theorem gather_value [CommMonoid R] (r : ℕ) (f : Fin r → R) : (gather r f).value=∏ i, f i := by
  induction r with
  | zero => simp [gather]
  | succ r ih => simp [gather, ih, Fin.prod_univ_succ]

abbrev Node (r D : ℕ) := Fin r → Fin (D+1)

def weight [One R] [Mul R] (bank : Pascal R D D) (x k : Node r D) : Work R :=
  gather r (fun i => bank.rows[x i][k i])

theorem weight_value [CommSemiring R] (r D : ℕ) (x k : Node r D) :
    (weight (pascal D D : Pascal R D D) x k).value = ∏ i, ((x i).val.choose (k i).val : R) := by
  rw [weight, gather_value]
  exact Finset.prod_congr rfl (fun i _ => pascal_value D D (x i) (k i))

end Paper7.LowerNewton

#print axioms Paper7.LowerNewton.pascal_value
#print axioms Paper7.LowerNewton.pascal_cost
#print axioms Paper7.LowerNewton.weight_value
