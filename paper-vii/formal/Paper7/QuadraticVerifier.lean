import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dense binary quadratic forms and their exact Walsh sums. Every recursive
polynomial is materialized as a vector and a square array, including zero and
diagonal coefficients. A pivot may be chosen at any remaining named variable. -/

namespace Paper7.QuadraticVerifier

open scoped BigOperators

abbrev F := ZMod 2
abbrev X (n : ℕ) := Fin n → F

def dot (l x : X n) : F := ∑ i, l i*x i

def bil (q : Fin n → Fin n → F) (x : X n) : F := dot (fun i => dot (q i) x) x

@[simp] theorem dot_add (l h x : X n) : dot (fun i => l i+h i) x = dot l x + dot h x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

@[simp] theorem dot_scale (c : F) (l x : X n) : dot (fun i => c*l i) x = c*dot l x := by
  simp [dot, Finset.mul_sum, mul_assoc]

@[simp] theorem dot_scale_right (c : F) (l x : X n) : dot (fun i => l i*c) x = c*dot l x := by
  simpa only [mul_comm c] using dot_scale c l x

@[simp] theorem bil_add (q r : Fin n → Fin n → F) (x : X n) :
    bil (fun i j => q i j+r i j) x = bil q x+bil r x := by simp [bil]

@[simp] theorem bil_outer (l h x : X n) : bil (fun i j => l i*h j) x = dot h x*dot l x := by simp [bil]

theorem dot_insert (l : X (n+1)) (p : Fin (n+1)) (a : F) (x : X n) :
    dot l (p.insertNth a x) = l p*a+dot (l ∘ p.succAbove) x := by
  unfold dot
  rw [Fin.sum_univ_succAbove _ p]
  simp

theorem field_square (u : F) : u*u=u := by decide +revert

theorem bil_insert (q : Fin (n+1) → Fin (n+1) → F) (p : Fin (n+1)) (a : F) (x : X n) :
    bil q (p.insertNth a x) = a*(q p p + dot (fun j => q p (p.succAbove j)+q (p.succAbove j) p) x)
       + bil (fun i j => q (p.succAbove i) (p.succAbove j)) x := by
  simp only [bil, dot_insert, Function.comp_def, dot_add, dot_scale_right]
  linear_combination q p p * (field_square a)

structure Affine (n : ℕ) where
  c : F
  linear : Vector F n

structure Poly (n : ℕ) where
  c : F
  linear : Vector F n
  cross : Vector (Vector F n) n

def Affine.l (a : Affine n) (i : Fin n) : F := a.linear[i.val]'i.isLt

def Poly.l (p : Poly n) (i : Fin n) : F := p.linear[i.val]'i.isLt

def Poly.q (p : Poly n) (i j : Fin n) : F := p.cross[i.val][j.val]

def affine (c : F) (l : X n) : Affine n := ⟨c, Vector.ofFn l⟩

def poly (c : F) (l : X n) (q : Fin n → Fin n → F) : Poly n :=
  ⟨c, Vector.ofFn l, Vector.ofFn fun i => Vector.ofFn (q i)⟩

@[simp] theorem affine_c (c : F) (l : X n) : (affine c l).c=c := rfl
@[simp] theorem affine_l (c : F) (l : X n) : (affine c l).l=l := by funext i; simp [affine, Affine.l]
@[simp] theorem poly_c (c : F) (l : X n) (q : Fin n → Fin n → F) : (poly c l q).c=c := rfl
@[simp] theorem poly_l (c : F) (l : X n) (q : Fin n → Fin n → F) : (poly c l q).l=l := by
  funext i; simp [poly, Poly.l]
@[simp] theorem poly_q (c : F) (l : X n) (q : Fin n → Fin n → F) : (poly c l q).q=q := by
  funext i j; simp [poly, Poly.q]

def Affine.eval (q : Affine n) (x : X n) : F := q.c+dot q.l x

def Poly.eval (q : Poly n) (x : X n) : F := q.c+dot q.l x+bil q.q x

def Affine.erase (l : Affine (n+1)) (p : Fin (n+1)) : Affine n :=
  affine l.c (l.l ∘ p.succAbove)

def Poly.erase (q : Poly (n+1)) (p : Fin (n+1)) : Poly n :=
  poly q.c (q.l ∘ p.succAbove) (fun i j => q.q (p.succAbove i) (p.succAbove j))

def Poly.slope (q : Poly (n+1)) (p : Fin (n+1)) : Affine n :=
  affine (q.l p+q.q p p) (fun j => q.q p (p.succAbove j)+q.q (p.succAbove j) p)

/-- Represents R+LH as an actual dense quadratic array. Diagonal entries
represent their Boolean square without changing the degree budget. -/
def Poly.addProduct (r : Poly n) (l h : Affine n) : Poly n :=
  poly (r.c+l.c*h.c) (fun j => r.l j+l.c*h.l j+h.c*l.l j)
    (fun i j => r.q i j+l.l i*h.l j)

theorem affine_insert (l : Affine (n+1)) (p : Fin (n+1)) (a : F) (x : X n) :
    l.eval (p.insertNth a x) = l.l p*a+(l.erase p).eval x := by
  simp only [Affine.eval, Affine.erase, dot_insert, affine_c, affine_l]
  ring

theorem polynomial_insert (q : Poly (n+1)) (p : Fin (n+1)) (a : F) (x : X n) :
    q.eval (p.insertNth a x) = a*(q.slope p).eval x+(q.erase p).eval x := by
  simp only [Poly.eval, Poly.slope, Poly.erase, dot_insert, bil_insert, Affine.eval,
    affine_c, affine_l, poly_c, poly_l, poly_q]
  ring

theorem addProduct_eval (r : Poly n) (l h : Affine n) (x : X n) :
    (r.addProduct l h).eval x = r.eval x+l.eval x*h.eval x := by
  simp only [Poly.eval, Poly.addProduct, Affine.eval, poly_c, poly_l, poly_q,
    dot_add, dot_scale, bil_add, bil_outer]
  ring

def phase (b : F) : ℤ := if b=0 then 1 else -1

def gap (q : Poly n) : ℤ := ∑ x : X n, phase (q.eval x)

theorem phase_two (l h r : F) :
    ∑ a : F, ∑ b : F, phase (a*(b+l)+(b*h+r)) = 2*phase (r+l*h) := by decide +revert

theorem phase_one (c r : F) :
    ∑ a : F, phase (a*c+r) = if c=0 then 2*phase r else 0 := by decide +revert

theorem sum_split (f : X (n+1) → ℤ) (p : Fin (n+1)) :
    ∑ x, f x = ∑ y : X n, ∑ a : F, f (p.insertNth a y) := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin (n+1) => F) p).sum_comp f, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem affine_constant (l : Affine n) (hl : ∀ i, l.l i=0) (x : X n) : l.eval x=l.c := by
  simp [Affine.eval, dot, hl]

theorem gap_isolated (q : Poly (n+1)) (p : Fin (n+1)) (h : ∀ i, (q.slope p).l i=0) :
    gap q = if (q.slope p).c=0 then 2*gap (q.erase p) else 0 := by
  unfold gap
  rw [sum_split _ p]
  simp only [polynomial_insert, affine_constant _ h, phase_one]
  split <;> simp_all [Finset.mul_sum]

/-- A nonzero cross coefficient exposes two pivot bits. Summing them leaves
exactly one smaller dense form and the integer multiplier two. -/
theorem gap_pivot (q : Poly (n+2)) (p : Fin (n+2)) (b : Fin (n+1)) (h : (q.slope p).l b=1) :
    gap q = 2*gap (((q.erase p).erase b).addProduct ((q.slope p).erase b) ((q.erase p).slope b)) := by
  unfold gap
  rw [sum_split _ p]
  rw [sum_split _ b]
  simp only [polynomial_insert, affine_insert, h, one_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm, phase_two, addProduct_eval]

theorem field_zero_or_one (u : F) : u=0 ∨ u=1 := by decide +revert

/-- The finite pivot search inspects the stored linear row. -/
def pivot (l : Affine n) : Option (Fin n) :=
  let support := Finset.univ.filter fun i => l.l i=1
  if h : support.Nonempty then some (support.min' h) else none

theorem pivot_some {l : Affine n} {i : Fin n} (h : pivot l=some i) : l.l i=1 := by
  unfold pivot at h
  dsimp only at h
  split at h
  next hs =>
    have e := Option.some.inj h
    rw [← e]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2
  · contradiction

theorem pivot_none {l : Affine n} (h : pivot l=none) (i : Fin n) : l.l i=0 := by
  unfold pivot at h
  dsimp only at h
  split at h
  · contradiction
  next hs =>
    exact (field_zero_or_one _).resolve_right fun he => hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩

structure Report where
  value : ℤ
  calls : ℕ
  cells : ℕ

def affineCells (n : ℕ) := 1+n

def polyCells (n : ℕ) := 1+n+n*n

def stopped (value : ℤ) (cells : ℕ) : Report := ⟨value,1,cells⟩

def doubled (cells : ℕ) (smaller : Report) : Report :=
  ⟨2*smaller.value,1+smaller.calls,cells+smaller.cells⟩

/-- The counters record recursive calls and entries of the materialized dense
arrays, including the current pivot search row. There is only one recursive
child at a pivot, independently of the number of nonzero cross coefficients. -/
def solve : (n : ℕ) → Poly n → Report
  | 0, q => stopped (phase q.c) 1
  | 1, q =>
    let l := q.slope 0
    let r := q.erase 0
    let cells := affineCells 0+polyCells 0
    if l.c=0 then doubled cells (solve 0 r) else stopped 0 cells
  | n+2, q =>
    let l := q.slope 0
    let r := q.erase 0
    let cells := affineCells (n+1)+polyCells (n+1)+(n+1)
    match pivot l with
    | none => if l.c=0 then doubled cells (solve (n+1) r) else stopped 0 cells
    | some b =>
      let lin := l.erase b
      let h := r.slope b
      let rem := r.erase b
      let next := rem.addProduct lin h
      doubled (cells+2*affineCells n+2*polyCells n) (solve n next)

theorem solve_correct : (n : ℕ) → (q : Poly n) → (solve n q).value = gap q
  | 0, q => by simp [solve, stopped, gap, Poly.eval, dot, bil]
  | 1, q => by
    have he := gap_isolated q (0 : Fin 1) (fun i => Fin.elim0 i)
    rw [he]
    dsimp only [solve]
    split
    · exact congrArg (fun z : ℤ => 2*z) (solve_correct 0 _)
    · rfl
  | n+2, q => by
    dsimp only [solve]
    split
    next h =>
      rw [gap_isolated q 0 (pivot_none h)]
      split
      · exact congrArg (fun z : ℤ => 2*z) (solve_correct (n+1) _)
      · rfl
    next b h =>
      rw [gap_pivot q 0 b (pivot_some h)]
      exact congrArg (fun z : ℤ => 2*z) (solve_correct n _)

/-- A polynomial bound on dense coefficient entries in all visited tables,
including intermediate slopes, erased forms, updated forms and pivot rows. -/
theorem solve_work : (n : ℕ) → (q : Poly n) →
    (solve n q).calls ≤ n+1 ∧ (solve n q).cells ≤ 12*(n+1)^3
  | 0, _ => by norm_num [solve, stopped]
  | 1, q => by
    dsimp only [solve]
    split <;> norm_num [doubled, stopped, affineCells, polyCells]
  | n+2, q => by
    dsimp only [solve]
    split
    next h =>
      split
      · have hh := solve_work (n+1) (q.erase 0)
        dsimp only [doubled, affineCells, polyCells]
        exact ⟨by omega, by nlinarith [hh.2]⟩
      · dsimp only [stopped, affineCells, polyCells]
        exact ⟨by omega, by nlinarith⟩
    next b h =>
      have hh := solve_work n (((q.erase 0).erase b).addProduct ((q.slope 0).erase b) ((q.erase 0).slope b))
      dsimp only [doubled, affineCells, polyCells]
      exact ⟨by omega, by nlinarith [hh.2]⟩

end Paper7.QuadraticVerifier

#print axioms Paper7.QuadraticVerifier.polynomial_insert
#print axioms Paper7.QuadraticVerifier.addProduct_eval
#print axioms Paper7.QuadraticVerifier.phase_two
#print axioms Paper7.QuadraticVerifier.gap_pivot
#print axioms Paper7.QuadraticVerifier.solve_correct
#print axioms Paper7.QuadraticVerifier.solve_work
