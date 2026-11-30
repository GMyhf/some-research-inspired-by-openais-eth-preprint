import Paper7.AlgebraTreeEliminationCorrect
import Paper7.AlgebraTreeDescent

/-! Materializing all parent generator columns evaluates the given tensor only
on pairs of already computed child basis vectors. -/

namespace Paper7.TreeDescent.Elimination

open scoped BigOperators
open Computation

def sumSteps {K : Type*} [AddZeroClass K] : (n : ℕ) → (Fin n → Computation K) → Computation K
  | 0, _ => pure 0
  | n+1, f => (f 0).bind fun h => (sumSteps n (fun i => f i.succ)).bind fun t => primitive (h+t)

theorem sum_value {K : Type*} [AddCommMonoid K] (n : ℕ) (f : Fin n → Computation K) :
    (sumSteps n f).value = ∑ i, (f i).value := by
  induction n with
  | zero => simp [sumSteps,Computation.pure]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change (f 0).value + (sumSteps n (fun i => f i.succ)).value = _
    rw [ih]

theorem sum_steps {K : Type*} [AddZeroClass K] (n c : ℕ) (f : Fin n → Computation K)
    (h : ∀ i, (f i).steps = c) : (sumSteps n f).steps = n*(c+1) := by
  induction n with
  | zero => simp [sumSteps,Computation.pure]
  | succ n ih =>
    change (f 0).steps + ((sumSteps n (fun i => f i.succ)).steps+1) = _
    rw [h,ih _ (fun i => h i.succ),Nat.succ_mul]
    omega

variable {K : Type*} [CommRing K] {w a b ra rb : ℕ}

def cell (M : (Fin a × Fin b) → Fin w → K) (x : Fin a → K) (y : Fin b → K)
    (k : Fin w) : Computation K :=
  sumSteps (a*b) (fun z =>
    let i := finProdFinEquiv.symm z
    (primitive (x i.1 * y i.2)).bind fun c => primitive (c*M i k))

/-- Child ranks count actual retained basis vectors, which may form empty families. -/
def columns (M : (Fin a × Fin b) → Fin w → K)
    (left : Fin ra → Fin a → K) (right : Fin rb → Fin b → K) :=
  table fun i : Fin (ra*rb) => table fun k : Fin w =>
    let z := finProdFinEquiv.symm i
    cell M (left z.1) (right z.2) k

theorem cell_value (M : (Fin a × Fin b) → Fin w → K) (x : Fin a → K) (y : Fin b → K)
    (k : Fin w) : (cell M x y k).value = tensorValue M x y k := by
  rw [cell,sum_value]
  change (∑ z : Fin (a*b), (fun i : Fin a × Fin b => x i.1*y i.2*M i k) (finProdFinEquiv.symm z)) = _
  calc
    _ = ∑ i : Fin a × Fin b, x i.1*y i.2*M i k :=
      Equiv.sum_comp finProdFinEquiv.symm (fun i => x i.1*y i.2*M i k)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [tensorValue,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem cell_steps (M : (Fin a × Fin b) → Fin w → K) (x : Fin a → K) (y : Fin b → K)
    (k : Fin w) : (cell M x y k).steps = a*b*3 :=
  sum_steps (a*b) 2 _ (fun _ => rfl)

theorem columns_value (M : (Fin a × Fin b) → Fin w → K)
    (l : Fin ra → Fin a → K) (r : Fin rb → Fin b → K) (i : Fin ra × Fin rb) :
    (columns M l r).value (finProdFinEquiv i) = tensorValue M (l i.1) (r i.2) := by
  funext k
  change (cell M (l (finProdFinEquiv.symm (finProdFinEquiv i)).1)
      (r (finProdFinEquiv.symm (finProdFinEquiv i)).2) k).value = _
  rw [Equiv.symm_apply_apply]
  exact cell_value M (l i.1) (r i.2) k

theorem columns_steps (M : (Fin a × Fin b) → Fin w → K)
    (l : Fin ra → Fin a → K) (r : Fin rb → Fin b → K) :
    (columns M l r).steps = 3*w*a*b*ra*rb := by
  simp [columns,table,cell_steps]
  ring

end Paper7.TreeDescent.Elimination

#print axioms Paper7.TreeDescent.Elimination.columns_value
#print axioms Paper7.TreeDescent.Elimination.columns_steps
