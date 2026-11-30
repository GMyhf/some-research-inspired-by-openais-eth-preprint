import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Binary named witnesses and their bounded additive hash exponents. -/

namespace Paper7.NormalBarrier.Isolation
open scoped BigOperators

def digits {w:ℕ} (x:Fin w→Bool) : ℕ := ∑i,if x i then 2^i.val else 0

theorem digits_cons {w:ℕ} (x:Fin (w+1)→Bool) :
    digits x=(if x 0 then 1 else 0)+2*digits (fun i:Fin w => x i.succ) := by
  unfold digits
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp [pow_succ,mul_comm]

theorem digits_lt {w:ℕ} (x:Fin w→Bool) : digits x<2^w := by
  induction w with
  | zero => simp [digits]
  | succ w ih =>
    have tail := ih (fun i => x i.succ)
    rw [digits_cons,pow_succ]
    cases x 0 <;> simp only [if_false,if_true,Bool.false_eq_true] <;> omega

theorem digits_injective (w:ℕ) : Function.Injective (@digits w) := by
  induction w with
  | zero => intro x y _; funext i; exact Fin.elim0 i
  | succ w ih =>
    intro x y eq
    rw [digits_cons,digits_cons (x := y)] at eq
    have answer : x 0=y 0 ∧ digits (fun i:Fin w => x i.succ)=digits (fun i:Fin w => y i.succ) := by
      cases hx:x 0 <;> cases hy:y 0 <;> simp [hx,hy] at eq ⊢ <;> omega
    have tail := ih answer.2
    funext i; refine Fin.cases answer.1 (fun j => congrFun tail j) i

def code {w:ℕ} (A:Finset (Fin w)) : ℕ := ∑i∈A,2^i.val

theorem code_eq {w:ℕ} (A:Finset (Fin w)) : code A=digits (fun i => decide (i∈A)) := by
  simp [code,digits]

theorem code_injective (w:ℕ) : Function.Injective (@code w) := by
  intro A B same
  rw [code_eq,code_eq B] at same
  have h := digits_injective w same
  ext i; simpa using congrFun h i

theorem code_lt {w:ℕ} (A:Finset (Fin w)) : code A<2^w := by rw [code_eq]; exact digits_lt _

def exponent {w:ℕ} (p:ℕ) (A:Finset (Fin w)) := ∑i∈A,2^i.val%p

def width (w p:ℕ) := 1+w*(p-1)

theorem exponent_lt {w p:ℕ} (hp:0<p) (A:Finset (Fin w)) : exponent p A<width w p := by
  have bound : exponent p A≤∑_i∈A,(p-1) := Finset.sum_le_sum fun i _ => by
    have m := Nat.mod_lt (2^i.val) hp; omega
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at bound
  have all := Finset.card_le_univ A
  simp only [Fintype.card_fin] at all
  exact Nat.lt_of_le_of_lt (bound.trans (Nat.mul_le_mul_right _ all)) (by dsimp [width]; omega)

theorem exponent_mod {w:ℕ} (p:ℕ) (A:Finset (Fin w)) : exponent p A%p=code A%p := by
  induction A using Finset.induction_on with
  | empty => simp [exponent,code]
  | @insert x A fresh ih =>
    simp only [exponent,code,Finset.sum_insert fresh] at ih ⊢
    rw [Nat.add_mod,Nat.mod_mod,ih,←Nat.add_mod]

end Paper7.NormalBarrier.Isolation

#print axioms Paper7.NormalBarrier.Isolation.code_injective
#print axioms Paper7.NormalBarrier.Isolation.exponent_mod
