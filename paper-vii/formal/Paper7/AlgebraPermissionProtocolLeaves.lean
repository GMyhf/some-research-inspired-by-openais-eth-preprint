import Paper7.AlgebraPositiveProtocol
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Transcript rectangles of the project's existing deterministic binary
communication trees, with arbitrary scalar-separated functions at each
terminal transcript. -/

namespace Paper7.PermissionProtocolLeaves

open FourierProtocol Finset
open scoped BigOperators Classical

variable {X Y : Type} {J : ℕ} {L : Type} [CommRing L]

def Leaf : Tree X Y → Type
  | .leaf _ => PUnit
  | .alice _ yes no | .bob _ yes no => Leaf yes ⊕ Leaf no

noncomputable instance leafFin (t : Tree X Y) : Fintype (Leaf t) := by
  induction t with
  | leaf b => exact inferInstanceAs (Fintype PUnit)
  | alice _ yes no yl nl | bob _ yes no yl nl => exact inferInstanceAs (Fintype (Leaf yes ⊕ Leaf no))

def path : (t : Tree X Y) → X → Y → Leaf t
  | .leaf _,_,_ => .unit
  | .alice test yes no,x,y => if test x then .inl (path yes x y) else .inr (path no x y)
  | .bob test yes no,x,y => if test y then .inl (path yes x y) else .inr (path no x y)

def left : (t : Tree X Y) → Leaf t → X → Bool
  | .leaf _,_,_ => true
  | .alice test yes no,i,x => Sum.elim (fun j => test x && left yes j x) (fun j => !(test x) && left no j x) i
  | .bob _ yes no,i,x => Sum.elim (fun j => left yes j x) (fun j => left no j x) i

def right : (t : Tree X Y) → Leaf t → Y → Bool
  | .leaf _,_,_ => true
  | .alice _ yes no,i,y => Sum.elim (fun j => right yes j y) (fun j => right no j y) i
  | .bob test yes no,i,y => Sum.elim (fun j => test y && right yes j y) (fun j => !(test y) && right no j y) i

theorem rectangle (t : Tree X Y) (i : Leaf t) (x : X) (y : Y) :
    left t i x = true ∧ right t i y = true ↔ i = path t x y := by
  induction t with
  | leaf b => cases i; simp [left,right,path]
  | alice ask l r hl hr =>
    change (_ ∧ _) ↔ (_ : Leaf l ⊕ Leaf r) = _
    cases i <;> cases h : ask x <;> simp [left,right,path,h,hl,hr]
  | bob ask l r hl hr =>
    change (_ ∧ _) ↔ (_ : Leaf l ⊕ Leaf r) = _
    cases i <;> cases h : ask y <;> simp [left,right,path,h,hl,hr]

theorem leaf_count (t : Tree X Y) : Fintype.card (Leaf t) ≤ 2^t.depth := by
  induction t with
  | leaf b => simp [Leaf,leafFin,Tree.depth]
  | alice ask l r hl hr | bob ask l r hl hr =>
    have both : Fintype.card (Leaf l ⊕ Leaf r) ≤ 2^(max l.depth r.depth+1) := by
      rw [Fintype.card_sum,pow_succ,Nat.mul_two]
      exact Nat.add_le_add (hl.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
        (hr.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))
    exact both

variable (t : Tree X Y) (a : Leaf t → Fin J → X → L) (b : Leaf t → Fin J → Y → L)

def eval (x : X) (y : Y) := ∑ j, a (path t x y) j x * b (path t x y) j y

def row (i : Leaf t) (j : Fin J) (x : X) := if left t i x then a i j x else 0

def col (i : Leaf t) (j : Fin J) (y : Y) := if right t i y then b i j y else 0

theorem expansion (x : X) (y : Y) :
    (∑ i : Leaf t, ∑ j : Fin J, row t a i j x * col t b i j y) = eval t a b x y := by
  classical
  rw [sum_eq_single (path t x y)]
  · have h := (rectangle t (path t x y) x y).mpr rfl
    simp only [row,col,h.1,h.2,if_true,eval]
  · intro i _ ne
    have h := mt (rectangle t i x y).mp ne
    by_cases hl : left t i x
    · have hr : ¬right t i y := fun hr => h ⟨hl,hr⟩
      simp [col,hr]
    · simp [row,hl]
  · simp

def answer : (t : Tree X Y) → Leaf t → Y → Bool
  | .leaf b,_,y => b y
  | .alice _ yes no,i,y | .bob _ yes no,i,y => Sum.elim (fun j => answer yes j y) (fun j => answer no j y) i

theorem actual_answer (t : Tree X Y) (x : X) (y : Y) : answer t (path t x y) y = t.eval x y := by
  induction t with
  | leaf _ => rfl
  | alice ask l r hl hr => cases h : ask x <;> simp [answer,path,Tree.eval,h,hl,hr]
  | bob ask l r hl hr => cases h : ask y <;> simp [answer,path,Tree.eval,h,hl,hr]

theorem indicator (t : Tree X Y) (x : X) (y : Y) :
    (∑ i : Leaf t, (if left t i x then 1 else 0 : ℚ) *
      (if right t i y then (answer t i y).toNat else 0 : ℚ)) = (t.eval x y).toNat := by
  have h := expansion t (J:=1) (fun _ _ _ => (1:ℚ)) (fun i _ y => ((answer t i y).toNat:ℚ)) x y
  simpa [row,col,eval,actual_answer] using h

#print axioms rectangle
#print axioms leaf_count
#print axioms expansion
#print axioms indicator

end Paper7.PermissionProtocolLeaves
