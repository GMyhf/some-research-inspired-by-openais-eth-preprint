import Paper7.BooleanIdeal
import Paper7.HomogeneousCompilation
import Mathlib.Algebra.BigOperators.Fin

/-! Actual selector DAGs; their exponentially many leaves, rather than a
free semantic multilinearization operation, are charged. -/

namespace Paper7.BooleanSelectors

open TreeDescent MvPolynomial BooleanSection HomogeneousCompilation
open scoped BigOperators Classical

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {I O : Type}

theorem map_eval (q : S →+* T) (f : R →+* S) (c : Circuit R I O)
    (x : I → S) (o : O) : q (c.evalMap f x o)=c.evalMap (q.comp f) (q∘x) o := by
  induction c with
  | wiring w =>
    simp only [Circuit.evalMap,Wire.evalMap]
    cases w o <;> rfl
  | gate op a b =>
    cases op <;> cases a <;> cases b <;>
      simp [Circuit.evalMap,Wire.evalMap,Op.eval]
  | seq p r hp hr =>
    simp only [Circuit.evalMap]
    rw [hr]
    congr 1
    funext i
    exact hp _ _
  | par p r hp hr => cases o <;> simp [Circuit.evalMap,hp,hr]
  | bundle ps h => exact h o x ()

def blendExpr (i : I) : Expr R (I ⊕ (Unit ⊕ Unit)) :=
  .binary .add (.atom (.inl (.inr (.inl ()))))
    (.binary .mul (.atom (.inl (.inl i)))
      (.binary .add (.atom (.inl (.inr (.inr ()))))
        (.binary .mul (.atom (.inr (-1))) (.atom (.inl (.inr (.inl ())))))))

def blend (i : I) (a b : Circuit R I Unit) : Circuit R I Unit :=
  .seq (.par (.wiring fun j => .inl j) (.par a b)) (blendExpr i).compile

theorem blend_cost (i : I) (a b : Circuit R I Unit) :
    (blend i a b).gates=a.gates+b.gates+4 := by
  simp [blend,Circuit.gates,blendExpr,Expr.ops]

theorem blend_value (f : R →+* S) (i : I) (a b : Circuit R I Unit) (x : I → S) :
    (blend i a b).evalMap f x ()=
      a.evalMap f x ()+x i*(b.evalMap f x ()-a.evalMap f x ()) := by
  simp [blend,Circuit.evalMap,expr_compile,blendExpr,Expr.evalMap,Wire.evalMap,Op.eval,sub_eq_add_neg]

def select : (k : ℕ) → (Fin k → I) → ((Fin k → Bool) → Circuit R I Unit) → Circuit R I Unit
  | 0, _, leaf => leaf Fin.elim0
  | k+1, ids, leaf => blend (ids 0)
      (select k (fun i => ids i.succ) (fun u => leaf (Fin.cons false u)))
      (select k (fun i => ids i.succ) (fun u => leaf (Fin.cons true u)))

theorem cost (k : ℕ) (ids : Fin k → I) (leaf : (Fin k → Bool) → Circuit R I Unit)
    (B : ℕ) (hb : ∀ u, (leaf u).gates≤B) : (select k ids leaf).gates+4≤2^k*(B+4) := by
  induction k with
  | zero => simpa [select] using Nat.add_le_add_right (hb Fin.elim0) 4
  | succ k ih =>
    rw [select,blend_cost,pow_succ]
    have hl := ih (fun i => ids i.succ) (fun u => leaf (Fin.cons false u)) (fun u => hb _)
    have hr := ih (fun i => ids i.succ) (fun u => leaf (Fin.cons true u)) (fun u => hb _)
    nlinarith

theorem boolean_value (f : R →+* S) (k : ℕ) (ids : Fin k → I)
    (leaf : (Fin k → Bool) → Circuit R I Unit) (u : I → Bool) :
    (select k ids leaf).evalMap f (fun i => bitValue (u i)) ()=
      (leaf (fun i => u (ids i))).evalMap f (fun i => bitValue (u i)) () := by
  induction k with
  | zero =>
    have he : (Fin.elim0 : Fin 0 → Bool)=(fun i => u (ids i)) := by
      funext i; exact i.elim0
    simp only [select,he]
  | succ k ih =>
    rw [select,blend_value,ih,ih]
    have hc : Fin.cons (u (ids 0)) (fun i => u (ids i.succ))=(fun i => u (ids i)) := by
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    cases h : u (ids 0) <;> simp only [bitValue,Bool.false_eq_true,if_false,if_true,zero_mul,add_zero,one_mul]
    · rw [← hc,h]
    · rw [← hc,h]
      ring

theorem variable_degree [DecidableEq I] (i j : I) :
    (X j : MvPolynomial I R).degreeOf i≤ if j=i then 1 else 0 := by
  rcases subsingleton_or_nontrivial R with h | h
  · letI := h
    rw [Subsingleton.elim (X j : MvPolynomial I R) 0]
    simp
  · letI := h
    simp [degreeOf_X,eq_comm]

theorem blend_degree [DecidableEq I] (i j : I) (A B : MvPolynomial I R) (d : ℕ)
    (ha : A.degreeOf i≤d) (hb : B.degreeOf i≤d) :
    (A+X j*(B-A)).degreeOf i≤d+(if j=i then 1 else 0) := by
  apply (degreeOf_add_le ..).trans
  apply max_le (ha.trans (Nat.le_add_right _ _))
  apply (degreeOf_mul_le ..).trans
  have hs : (B-A).degreeOf i≤d := (degreeOf_sub_le ..).trans (max_le hb ha)
  have hx := variable_degree (R:=R) i j
  omega

theorem degree [DecidableEq I] (k : ℕ) (ids : Fin k → I)
    (leaf : (Fin k → Bool) → Circuit R I Unit) (i : I) (d : ℕ)
    (hd : ∀ u, ((leaf u).evalMap C X ()).degreeOf i≤d) :
    ((select k ids leaf).evalMap C X ()).degreeOf i≤d+∑ j, if ids j=i then 1 else 0 := by
  induction k with
  | zero => simpa [select] using hd Fin.elim0
  | succ k ih =>
    rw [select,blend_value,Fin.sum_univ_succ]
    have hl := ih (fun j => ids j.succ) (fun u => leaf (Fin.cons false u)) (fun u => hd _)
    have hr := ih (fun j => ids j.succ) (fun u => leaf (Fin.cons true u)) (fun u => hd _)
    have hh := blend_degree i (ids 0) _ _ _ hl hr
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

#print axioms map_eval
#print axioms cost
#print axioms boolean_value
#print axioms degree

end Paper7.BooleanSelectors
