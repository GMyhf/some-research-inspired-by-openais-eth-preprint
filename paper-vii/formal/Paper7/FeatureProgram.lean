import Paper7.FeatureMoments
import Mathlib.Data.Fintype.EquivFin

/-! Numerical feature programs with certified local affine and bilinear
transitions. These are genuine shared programs, and erasing coefficients
produces the support/context graph used by the weighted compiler. -/

namespace Paper7.FeatureProgram

open SharedCircuit FeatureContexts FeatureMoments
open scoped BigOperators

variable {B R : Type*} [DecidableEq B] [CommSemiring R]

inductive Gate (B R : Type*) (d n : ℕ) where
  | constant (c : Fin d → R)
  | input (i : B) (v : Bool → Fin d → R)
  | affine (a b : Fin n) (c : Fin d → R) (A B : Fin d → Fin d → R)
  | bilinear (a b : Fin n) (T : Fin d → Fin d → Fin d → R)

def Gate.shape {d n : ℕ} : Gate B R d n → FeatureContexts.Gate B n
  | .constant _ => .constant
  | .input i _ => .input i
  | .affine a b _ _ _ => .affine a b
  | .bilinear a b _ => .bilinear a b

def Gate.value (x : B → Bool) {d n : ℕ} (g : Gate B R d n)
    (old : Fin n → Fin d → R) : Fin d → R :=
  match g with
  | .constant c => c
  | .input i v => v (x i)
  | .affine a b c A B' => fun j => c j+∑ k, A j k*old a k+∑ k, B' j k*old b k
  | .bilinear a b T => fun j => ∑ k, ∑ l, T j k l*(old a k*old b l)

def erase {d : ℕ} : {n : ℕ} → Program (Gate B R d) n → Program (FeatureContexts.Gate B) n
  | _, .empty => .empty
  | _, .push p g => .push (erase p) g.shape

def values {d n : ℕ} (p : Program (Gate B R d) n) (x : B → Bool) :=
  p.run (Gate.value x)

theorem value_depends {d n : ℕ} (p : Program (Gate B R d) n) (a : Fin n) (j : Fin d) :
    Depends (supports (erase p) a) (fun x => values p x a j) := by
  induction p generalizing j with
  | empty => exact a.elim0
  | push p g ih =>
    refine Fin.cases ?_ (fun k => ih k j) a
    intro x y hxy
    change Gate.value x g (values p x) j=Gate.value y g (values p y) j
    cases g with
    | constant c => rfl
    | input i v =>
      change v (x i) j=v (y i) j
      rw [hxy i (by simp [supports,erase,Program.run,Gate.shape,FeatureContexts.Gate.support])]
    | affine i l c A B' =>
      have hL (k : Fin d) : values p x i k=values p y i k :=
        ih i k x y (fun b hb => hxy b (Finset.mem_union_left _ hb))
      have hR (k : Fin d) : values p x l k=values p y l k :=
        ih l k x y (fun b hb => hxy b (Finset.mem_union_right _ hb))
      simp only [Gate.value,hL,hR]
    | bilinear i l T =>
      have hL (k : Fin d) : values p x i k=values p y i k :=
        ih i k x y (fun b hb => hxy b (Finset.mem_union_left _ hb))
      have hR (k : Fin d) : values p x l k=values p y l k :=
        ih l k x y (fun b hb => hxy b (Finset.mem_union_right _ hb))
      simp only [Gate.value,hL,hR]

section Raw

variable {G : ℕ → Type*} {A : Type*} {d : ℕ}

def translate (gate : {n : ℕ} → G n → Gate B R d n) :
    {n : ℕ} → Program G n → Program (Gate B R d) n
  | _, .empty => .empty
  | _, .push p g => .push (translate gate p) (gate g)

omit [DecidableEq B] in
/-- The certificate is local to each actual primitive. Its conclusion for
the whole shared execution follows by register induction. -/
theorem translated_values
    (raw : (B → Bool) → {n : ℕ} → G n → (Fin n → A) → A)
    (gate : {n : ℕ} → G n → Gate B R d n) (observe : A → Fin d → R)
    (local_correct : ∀ (x : B → Bool) {n : ℕ} (g : G n) (old : Fin n → A),
      Gate.value x (gate g) (fun i => observe (old i))=observe (raw x g old))
    {n : ℕ} (p : Program G n) (x : B → Bool) :
    values (translate gate p) x=fun i => observe (p.run (raw x) i) := by
  induction p with
  | empty => funext i; exact i.elim0
  | push p g ih =>
    funext i
    refine Fin.cases ?_ (fun k => congrFun ih k) i
    change Gate.value x (gate g) (values (translate gate p) x)=_
    rw [ih,local_correct]
    rfl

end Raw

section OneHot

variable {A : Type*} [Fintype A]

noncomputable def indicator (x : A) (k : Fin (Fintype.card A)) : R :=
  if Fintype.equivFin A x=k then 1 else 0

noncomputable def binaryTable (h : A → A → A)
    (j k l : Fin (Fintype.card A)) : R :=
  if Fintype.equivFin A (h ((Fintype.equivFin A).symm k) ((Fintype.equivFin A).symm l))=j
    then 1 else 0

theorem indicator_transition (h : A → A → A) (x y : A) (j : Fin (Fintype.card A)) :
    (∑ k, ∑ l, binaryTable (R:=R) h j k l*(indicator x k*indicator y l))=
      indicator (h x y) j := by
  classical
  simp [indicator,binaryTable,mul_ite]

end OneHot

#print axioms value_depends
#print axioms translated_values
#print axioms indicator_transition

end Paper7.FeatureProgram
