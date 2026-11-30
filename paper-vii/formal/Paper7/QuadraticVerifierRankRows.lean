import Paper7.QuadraticVerifierCount
import Mathlib.Algebra.CharP.Two

/-! Actual coefficient arithmetic for reducing a system of binary
quadratic rows. Diagonal entries contribute to the affine part; the
coefficient of xi*xj with i≠j is the sum of the two stored directions. -/

namespace Paper7.QuadraticVerifier.RankReduction
open scoped BigOperators

abbrev Col (n : ℕ) := Fin n × Fin n

def mixed (q : Poly n) (t : Col n) : F :=
  if t.1=t.2 then 0 else q.q t.1 t.2 + q.q t.2 t.1

def affinePart (q : Poly n) := affine q.c (fun i => q.l i + q.q i i)

def plus (q s : Poly n) := poly (q.c+s.c) (fun i => q.l i+s.l i) (fun i j => q.q i j+s.q i j)

theorem plus_eval (q s : Poly n) (x : X n) : (plus q s).eval x=q.eval x+s.eval x := by
  simp only [plus,Poly.eval,poly_c,poly_l,poly_q,dot_add,bil_add]
  ring

theorem mixed_plus (q s : Poly n) (i : Col n) : mixed (plus q s) i=mixed q i+mixed s i := by
  simp only [mixed,plus,poly_q]
  split_ifs <;> ring

theorem affine_eval (q : Poly n) (zero : ∀ i, mixed q i=0) (x : X n) :
    q.eval x=(affinePart q).eval x := by
  let u (i j : Fin n) := if i<j then q.q i j*x j*x i else 0
  have piece (i j : Fin n) : q.q i j*x j*x i = u i j+u j i+(if i=j then q.q i i*x i else 0) := by
    rcases lt_trichotomy i j with small | eql | large
    · simp [u,small,small.ne,small.asymm]
    · subst j
      simp [u,mul_assoc,field_square]
    · have sum := zero (i,j)
      simp only [mixed,large.ne',if_false] at sum
      have eq : q.q i j=q.q j i := CharTwo.add_eq_zero.mp sum
      simp [u,large,large.ne',large.asymm,eq]
      ring
  have diagonal : bil q.q x = ∑ i,q.q i i*x i := by
    change (∑ i,(∑ j,q.q i j*x j)*x i)=_
    simp_rw [Finset.sum_mul,piece,Finset.sum_add_distrib]
    have swap : (∑ i,∑ j,u j i)=∑ i,∑ j,u i j := Finset.sum_comm
    rw [swap,CharTwo.add_self_eq_zero,zero_add]
    simp
  simp only [Poly.eval,Affine.eval,affinePart,affine_c,affine_l,dot_add,diagonal]
  exact add_assoc .. 

def columns (n : ℕ) : List (Col n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))

theorem column_mem (i : Col n) : i∈columns n := by
  rcases i with ⟨i,j⟩
  simp [columns]

def seek (q : Poly n) : List (Col n) → Option (Col n) × ℕ
  | [] => (none,0)
  | t::ts =>
    if mixed q t=0 then
      let next := seek q ts
      (next.1,next.2+1)
    else (some t,1)

theorem seek_find (q : Poly n) (cs : List (Col n)) :
    (seek q cs).1 = cs.find? (fun i => mixed q i≠0) := by
  induction cs with
  | nil => rfl
  | cons j js ih => by_cases h : mixed q j=0 <;> simp [seek,h,ih]

theorem seek_length (q : Poly n) (cs : List (Col n)) : (seek q cs).2≤cs.length := by
  induction cs with
  | nil => rfl
  | cons j js ih => by_cases h : mixed q j=0 <;> simp [seek,h]; omega

theorem columns_length (n : ℕ) : (columns n).length=n*n := by
  simp [columns,List.length_flatMap]

def crossPivot (q : Poly n) : Option (Col n) := (seek q (columns n)).1

theorem crossPivot_some (q : Poly n) {t : Col n} (hit : crossPivot q=some t) : mixed q t=1 := by
  rw [crossPivot,seek_find] at hit
  have e := List.find?_some hit
  have ne : mixed q t≠0 := by simpa using e
  exact (field_zero_or_one _).resolve_left ne

theorem crossPivot_none (q : Poly n) (hit : crossPivot q=none) (t : Col n) : mixed q t=0 := by
  rw [crossPivot,seek_find] at hit
  have nope := List.find?_eq_none.mp hit t (column_mem t)
  simpa using nope

def clearColumn (c : Col n) (p q : Poly n) := if mixed q c=0 then q else plus q p

theorem cleared (c : Col n) (p q : Poly n) (hit : mixed p c=1) : mixed (clearColumn c p q) c=0 := by
  unfold clearColumn
  split_ifs with h
  · exact h
  · rw [mixed_plus,(field_zero_or_one _).resolve_left h,hit]
    decide

theorem clear_preserves (c : Col n) (p q : Poly n) (j : Col n) (hp : mixed p j=0) (hq : mixed q j=0) :
    mixed (clearColumn c p q) j=0 := by unfold clearColumn; split_ifs <;> simp [mixed_plus,hp,hq]

theorem clear_at_zero (c : Col n) (p q : Poly n) (x : X n) (hp : p.eval x=0) :
    (clearColumn c p q).eval x=q.eval x := by unfold clearColumn; split_ifs <;> simp [plus_eval,hp]

/-- Eliminate one nonconstant affine equation using an actual nonzero
coefficient, and substitute its explicitly solved input in every row. -/
def fill (h : Affine (n+1)) (p : Fin (n+1)) (x : X n) : X (n+1) :=
  p.insertNth ((h.erase p).eval x) x

def replace (h : Affine (n+1)) (p : Fin (n+1)) (q : Poly (n+1)) : Poly n :=
  (q.erase p).addProduct (h.erase p) (q.slope p)

theorem replace_eval (h : Affine (n+1)) (p : Fin (n+1)) (q : Poly (n+1)) (x : X n) :
    (replace h p q).eval x=q.eval (fill h p x) := by
  rw [replace,addProduct_eval,fill,polynomial_insert,add_comm]

theorem fill_solution (h : Affine (n+1)) (p : Fin (n+1)) (hit : h.l p=1) (x : X n) :
    h.eval (fill h p x)=0 := by
  rw [fill,affine_insert,hit,one_mul,CharTwo.add_self_eq_zero]

theorem solution_fill (h : Affine (n+1)) (p : Fin (n+1)) (hit : h.l p=1) {x : X (n+1)}
    (zero : h.eval x=0) : fill h p (x∘p.succAbove)=x := by
  have inv := Fin.insertNth_self_removeNth p x
  change p.insertNth (x p) (x∘p.succAbove)=x at inv
  have eq := affine_insert h p (x p) (x∘p.succAbove)
  rw [inv,zero,hit,one_mul] at eq
  rw [fill,←CharTwo.add_eq_zero.mp eq.symm,inv]

theorem remove_fill (h : Affine (n+1)) (p : Fin (n+1)) (x : X n) :
    (fill h p x) ∘ p.succAbove=x := by funext i; simp [fill]

end Paper7.QuadraticVerifier.RankReduction

#print axioms Paper7.QuadraticVerifier.RankReduction.affine_eval
#print axioms Paper7.QuadraticVerifier.RankReduction.replace_eval
#print axioms Paper7.QuadraticVerifier.RankReduction.solution_fill
