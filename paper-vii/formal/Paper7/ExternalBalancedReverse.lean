import Paper7.SharedCircuit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi

/-! A reverse topological pass over the shared register program. The weight
from every use is added to the same register and grade; a stopped register
keeps one accumulated multiplier. -/

noncomputable section

namespace Paper7.BalancedFactors.Profiles.Reverse

open Finset SharedCircuit
open scoped BigOperators Classical

variable {J R : Type} [Fintype J] [CommRing R]

abbrev Rows (J R : Type) (n : ℕ) := Fin n × J → R

structure Layer (J R : Type) (n : ℕ) where
  value : J → R
  stop : J → Bool
  transfer : J → Rows J R n

abbrev Tape (J R : Type) (n : ℕ) := Program (Layer J R) n

def entries {n : ℕ} (P : Tape J R n) (z : Fin n × J) : R :=
  P.run (fun g _ => g.value) z.1 z.2

def form {X : Type} [Fintype X] (v : X → R) : (X → R) →ₗ[R] R :=
  ∑ i, v i • LinearMap.proj i

@[simp] theorem form_apply {X : Type} [Fintype X] (v w : X → R) : form v w = ∑ i, v i * w i := by
  simp [form,LinearMap.sum_apply,smul_eq_mul]

@[simp] theorem form_point {X : Type} [Fintype X] [DecidableEq X] (v : X → R) (i : X) (c : R) :
    form v (Pi.single i c) = v i * c := by
  simp [form_apply,Pi.single_apply,mul_ite]

def pushRows {n : ℕ} (head : J → R) (tail : Rows J R n) : Rows J R (n+1) :=
  fun z => Fin.cases (head z.2) (fun i => tail (i,z.2)) z.1

omit [Fintype J] [CommRing R] in
theorem entries_push {n : ℕ} (old : Tape J R n) (g : Layer J R n) :
    entries (old.push g) = pushRows g.value (entries old) := by
  funext ⟨i,j⟩
  cases i using Fin.cases <;> rfl

theorem form_push {n : ℕ} (head : J → R) (tail : Rows J R n) (w : Rows J R (n+1)) :
    form (pushRows head tail) w = (∑ j, head j * w (0,j)) + form tail (fun z => w (z.1.succ,z.2)) := by
  simp only [form_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,pushRows,Fin.cases_zero,Fin.cases_succ]

/-- Drop the newest register and add its contributions to all earlier
positions. Several wires may use exactly the same prior register and grade. -/
def propagate {n : ℕ} (g : Layer J R n) (w : Rows J R (n+1)) : Rows J R n :=
  (fun z => w (z.1.succ,z.2)) + ∑ j, w (0,j) • g.transfer j

def sweep : {n : ℕ} → Tape J R n → Rows J R n → Rows J R n
  | _,.empty,_ => fun z => z.1.elim0
  | _,.push old g,w => pushRows (fun j => if g.stop j then w (0,j) else 0) (sweep old (propagate g w))

def valid : {n : ℕ} → Tape J R n → Prop
  | _,.empty => True
  | _,.push old g => valid old ∧ ∀ j, if g.stop j then g.transfer j = 0 else
      g.value j = form (entries old) (g.transfer j)

def stops {n : ℕ} (P : Tape J R n) (z : Fin n × J) : Bool :=
  P.run (fun g _ => g.stop) z.1 z.2

theorem sweep_stops {n : ℕ} (P : Tape J R n) (w : Rows J R n) (z : Fin n × J)
    (high : stops P z = false) : sweep P w z = 0 := by
  induction P with
  | empty => exact z.1.elim0
  | @push n old g ih =>
    rcases z with ⟨i,j⟩
    cases i using Fin.cases with
    | zero => change (if g.stop j then _ else _) = _; change g.stop j = false at high; simp [high]
    | succ i => exact ih (propagate g w) (i,j) high

/-- The polynomial pairing before and after the complete pass is equal. -/
theorem sweep_preserves {n : ℕ} (P : Tape J R n) (correct : valid P) (w : Rows J R n) :
    form (entries P) w = form (entries P) (sweep P w) := by
  induction P with
  | empty => simp [form_apply]
  | @push n old g ih =>
    let v := entries old
    let keep j := if g.stop j then w (0,j) else 0
    have one j : g.value j * w (0,j) = g.value j * keep j + w (0,j) * form v (g.transfer j) := by
      have h := correct.2 j
      cases hs : g.stop j <;> simp [hs,keep,v] at h ⊢ <;> simp [h,mul_comm]
    have all := Finset.sum_congr (s₁ := univ) rfl (fun j _ => one j)
    rw [Finset.sum_add_distrib] at all
    simp only [entries_push]
    change form (pushRows g.value v) w = form (pushRows g.value v) (pushRows keep (sweep old (propagate g w)))
    rw [form_push,form_push]
    change (∑ j, g.value j * w (0,j)) + form v (fun z => w (z.1.succ,z.2)) =
      (∑ j, g.value j * keep j) + form v (sweep old (propagate g w))
    rw [← ih correct.1 (propagate g w), propagate, map_add, map_sum]
    simp only [map_smul,smul_eq_mul]
    rw [all]
    dsimp only [v]
    ac_rfl

#print axioms sweep_stops
#print axioms sweep_preserves

end Paper7.BalancedFactors.Profiles.Reverse
