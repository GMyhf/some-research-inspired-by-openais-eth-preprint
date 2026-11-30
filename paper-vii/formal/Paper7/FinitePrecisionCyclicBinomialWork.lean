import Paper7.AlgebraTreeEliminationOps
import Paper7.NormalBarrierSparseWalshCIBitRows
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Size

/-! Exact integer binomial prefixes for cyclic-word Newton evaluation. The
recorded work uses the existing width-specific bit-row kernels for an unsigned
comparison, subtraction, multiplication and quotient/remainder. -/
namespace Paper7.FinitePrecision.CyclicWork

open TreeDescent.Elimination TreeDescent.Elimination.Computation
open NormalBarrier.SparseWalshCI.BitRows

def width (c D : ℕ) := (D+1)*(c+(D+1).size+1)

private theorem index_small (c D : ℕ) : (D+1).size ≤ width c D := by
  unfold width
  nlinarith

theorem denominator_fits {c D j : ℕ} (hj : j≤D) : j+1<2^width c D :=
  (Nat.size_le_size (Nat.succ_le_succ hj)).trans (index_small c D) |> Nat.size_le.mp

theorem input_fits {c D x : ℕ} (hx : x<2^c) : x<2^width c D :=
  hx.trans_le (Nat.pow_le_pow_right (by decide) (by unfold width; nlinarith))

theorem coefficient_fits {c D x j : ℕ} (hx : x<2^c) (hj : j≤D) : x.choose j < 2^width c D := by
  calc
    x.choose j ≤ x^j := Nat.choose_le_pow _ _
    _ ≤ (2^c)^j := Nat.pow_le_pow_left hx.le _
    _ = 2^(c*j) := (pow_mul ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) (by
      have h := Nat.mul_le_mul_left c hj
      unfold width
      nlinarith only [h,Nat.zero_le (D*(D+1).size),Nat.zero_le (D+1).size,Nat.zero_le c,Nat.zero_le D])

theorem numerator_fits {c D x j : ℕ} (hx : x<2^c) (hj : j≤D) :
    x.choose j*(x-j)<2^width c D := by
  calc
    _ ≤ (2^c)^j*2^c := Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hx.le _)) ((Nat.sub_le ..).trans hx.le)
    _ = 2^(c*(j+1)) := by rw [pow_mul,pow_succ]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by
      have h := Nat.mul_le_mul_left c (Nat.succ_le_succ hj)
      unfold width
      nlinarith only [h,Nat.zero_le (D*(D+1).size),Nat.zero_le (D+1).size,Nat.zero_le D])

def kernel (op : Op) (w : ℕ) (v : α) : Computation α := ⟨v,(code op w).length⟩

def next (w x j a : ℕ) : Computation ℕ :=
  (kernel .lt w (decide (j<x))).bind fun active => if active then
    (kernel .sub w (x-j)).bind fun gap => (kernel .mul w (a*gap)).bind fun u =>
    kernel .divrem w (u/(j+1)) else pure 0

theorem step_exact (w x j : ℕ) : (next w x j (x.choose j)).value=x.choose (j+1) := by
  by_cases h : j<x
  · simp only [next,kernel,Computation.bind,decide_eq_true h,if_true]
    rw [←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]
  · simp only [next,kernel,Computation.bind,decide_eq_false h,Bool.false_eq_true,if_false,Computation.pure]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

theorem step_bits (w x j a : ℕ) : (next w x j a).steps ≤ 80*(w+1)^2 := by
  by_cases h : j<x <;> simp [next,kernel,Computation.bind,Computation.pure,h]
  · nlinarith only [fee .lt w,fee .sub w,fee .mul w,fee .divrem w]
  · nlinarith only [fee .lt w]

def bank (w x : ℕ) : (D : ℕ) → Computation (Fin (D+1) → ℕ)
  | 0 => pure (fun _ => 1)
  | j+1 => (bank w x j).bind fun a =>
    (next w x j (a (Fin.last j))).map fun u => Fin.lastCases u a

theorem bank_value (w x D : ℕ) (i : Fin (D+1)) : (bank w x D).value i=x.choose i.val := by
  induction D with
  | zero =>
    have e : i=0 := Fin.ext (by omega)
    subst i
    simp [bank,Computation.pure]
  | succ D ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [bank,Computation.bind,Computation.map,Fin.lastCases_last,Fin.val_last,ih,step_exact]
    · simpa only [bank,Computation.bind,Computation.map,Fin.lastCases_castSucc,Fin.coe_castSucc] using ih j

theorem bank_bits (w x D : ℕ) : (bank w x D).steps ≤ D*(80*(w+1)^2) := by
  induction D with
  | zero => exact Nat.zero_le _
  | succ D ih =>
    change (bank w x D).steps+(next w x D _).steps≤_
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih (step_bits ..)

end Paper7.FinitePrecision.CyclicWork

#print axioms Paper7.FinitePrecision.CyclicWork.numerator_fits
#print axioms Paper7.FinitePrecision.CyclicWork.bank_value
#print axioms Paper7.FinitePrecision.CyclicWork.bank_bits
