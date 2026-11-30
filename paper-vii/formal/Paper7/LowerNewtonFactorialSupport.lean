import Paper7.LowerNewtonLayout
import Paper7.NewtonDenseCoefficients
import Paper7.FinitePrecisionSparseBounds

/-! The P3 support is emitted through bounded prefixes. Its cost lookup uses
one materialized table of stripped factorials. A potentially very large
ambient side is truncated by the necessary half-order inequality. -/

namespace Paper7.LowerNewton.FactorialSupport

open Paper7.FinitePrecision Paper7.DenseNewton Paper7.LowerNewton.Enumeration
open scoped BigOperators
variable {r : ℕ}

def cap (last : Fin r → ℕ) (p : ℕ) (i : Fin r) := min (last i) (2*p-1)

def extend (last : Fin r → ℕ) (p : ℕ) (x : ClosedBox (cap last p)) : ClosedBox last :=
  fun i => ⟨(x i).val, x i |>.isLt |>.trans_le (Nat.succ_le_succ (min_le_left _ _))⟩

theorem extend_injective (last : Fin r → ℕ) (p : ℕ) : Function.Injective (extend last p) := by
  intro x y h
  funext i
  exact Fin.ext (congrArg (fun v => (v i).val) h)

theorem two_order {K n : ℕ} {f : Factor K} (rep : Represents f n) :
    f.twos=n.factorization 2 := by
  obtain ⟨u,odd,eq,_⟩ := rep
  have nz : u≠0 := fun h => by simp [h] at odd
  rw [eq,Nat.factorization_mul (by positivity) nz,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two]
  have uo := Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ u by
    have rem := Nat.odd_iff.mp odd
    intro bad
    have hd := Nat.mod_eq_zero_of_dvd bad
    omega)
  rw [uo,Nat.add_zero]

def index (last : Fin r → ℕ) (p : ℕ) (i : Fin r) (a : Fin (cap last p i+1)) :
    Fin (2*p-1+1) :=
  ⟨a.val, a.isLt.trans_le (Nat.succ_le_succ (min_le_right _ _))⟩

def charges (last : Fin r → ℕ) (p : ℕ) : Charge (cap last p) :=
  let bank := (factorials p (2*p-1)).entries
  fun i a => bank[index last p i a].twos

theorem charges_original (last : Fin r → ℕ) (p : ℕ) (i : Fin r) (a : Fin (cap last p i+1)) :
    charges last p i a = a.val.factorial.factorization 2 :=
  two_order (factorials_value p (2*p-1) (index last p i a))

def found (last : Fin r → ℕ) (p : ℕ) := scan r (cap last p) (charges last p) p

def rows (last : Fin r → ℕ) (p : ℕ) := (found last p).rows.map (extend last p)

theorem small_mem (last : Fin r → ℕ) (p : ℕ) (x : ClosedBox (cap last p)) :
    x∈(found last p).rows ↔ retained p (extend last p x) := by
  unfold found
  rw [admitted,retained_iff,factorialWeight,Nat.factorization_prod_apply
    (fun i _ => Nat.factorial_ne_zero ((extend last p x) i).val)]
  simp only [charges_original,extend]

theorem coordinates {last : Fin r → ℕ} {p : ℕ} {x : ClosedBox last} (kept : retained p x)
    (i : Fin r) : (x i).val≤cap last p i := by
  have half := sum_halves_lt kept
  have le : (x i).val/2 ≤ ∑ j, (x j).val/2 := Finset.single_le_sum (f:=fun j => (x j).val/2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have side : (x i).val<last i+1 := (x i).isLt
  apply Nat.le_min.mpr
  omega

theorem membership (last : Fin r → ℕ) (p : ℕ) (x : ClosedBox last) :
    x∈rows last p ↔ retained p x := by
  rw [rows,List.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (small_mem ..).mp hy
  · intro hx
    let y : ClosedBox (cap last p) := fun i => ⟨(x i).val,Nat.lt_succ_of_le (coordinates hx i)⟩
    have same : extend last p y=x := by funext i; apply Fin.ext; rfl
    exact ⟨y,(small_mem ..).mpr (same ▸ hx),same⟩

theorem order (last : Fin r → ℕ) (p : ℕ) : (rows last p).Pairwise Earlier := by
  rw [rows,List.pairwise_map]
  apply (ordered r (cap last p) (charges last p) p).imp
  intro x y earlier reverse
  exact earlier fun i => reverse i

theorem down (last : Fin r → ℕ) (p : ℕ) : Downward (rows last p) := by
  intro x hx y le
  exact (membership ..).mpr (retained_lower ((membership ..).mp hx) le)

theorem true_height (last : Fin r → ℕ) (p : ℕ) : height (rows last p) ≤ (rows last p).length :=
  actual_height _ (order last p) (down last p)

theorem work (last : Fin r → ℕ) (p : ℕ) (hp : 0<p) :
    (found last p).steps ≤ (r+1)*(2*p-1+3)*(rows last p).length := by
  rw [rows,List.length_map]
  apply scan_cost _ _ _ _ _ _ _ hp
  · intro i
    simp [charges_original]
  · intro i
    exact min_le_right .. 

end Paper7.LowerNewton.FactorialSupport

#print axioms Paper7.LowerNewton.FactorialSupport.membership
#print axioms Paper7.LowerNewton.FactorialSupport.order
#print axioms Paper7.LowerNewton.FactorialSupport.true_height
#print axioms Paper7.LowerNewton.FactorialSupport.work
