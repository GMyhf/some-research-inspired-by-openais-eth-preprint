import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! An ordered Boolean decoder on the actual finite scalar values yields
a strictly sign-correct polynomial whose degree is at most the number
of adjacent label changes. The roots are the explicit gap midpoints. -/

noncomputable section
namespace Paper7.ReadoutSwitches
open Polynomial
open scoped Polynomial

def strictLabel (b:Bool) (v:ℝ) := if b then 0<v else v<0

theorem strict_pos {b:Bool} {v c:ℝ} (h:strictLabel b v) (hc:0<c) : strictLabel b (c*v) := by
  cases b <;> simp only [strictLabel,Bool.false_eq_true,if_false,if_true] at h ⊢
  · exact mul_neg_of_pos_of_neg hc h
  · exact mul_pos hc h

theorem strict_flip {a b:Bool} {v c:ℝ} (h:strictLabel b v) (hc:c<0) (ne:a≠b) : strictLabel a (c*v) := by
  cases a <;> cases b <;> simp_all [strictLabel,mul_pos_of_neg_of_neg,mul_neg_of_neg_of_pos]

def switches (D:ℝ→Bool) : List ℝ→ℕ
  | [] => 0
  | [_] => 0
  | x::y::ys => (if D x=D y then 0 else 1)+switches D (y::ys)

def fit (D:ℝ→Bool) : List ℝ→Polynomial ℝ
  | [] => 1
  | [x] => if D x then 1 else -1
  | x::y::ys => if D x=D y then fit D (y::ys)
      else (X-C ((x+y)/2))*fit D (y::ys)

theorem fit_degree (D:ℝ→Bool) (xs:List ℝ) : (fit D xs).natDegree≤switches D xs := by
  match xs with
  | [] => simp [fit,switches]
  | [x] => cases h:D x <;> simp [fit,switches,h]
  | x::y::ys =>
    have bound := fit_degree D (y::ys)
    by_cases same:D x=D y
    · simpa [fit,switches,same] using bound
    · simp only [fit,switches,same,if_false]
      exact (natDegree_mul_le ..).trans (Nat.add_le_add (natDegree_X_sub_C_le _) bound)
termination_by xs.length

theorem fit_sign (D:ℝ→Bool) (x:ℝ) (xs:List ℝ) (sorted:(x::xs).Pairwise (·<·)) :
    (∀a≤x,strictLabel (D x) ((fit D (x::xs)).eval a)) ∧
    ∀a∈x::xs,strictLabel (D a) ((fit D (x::xs)).eval a) := by
  cases xs with
  | nil =>
    cases h:D x <;> simp [fit,strictLabel,h]
  | cons y ys =>
    obtain ⟨all,rest⟩ := List.pairwise_cons.mp sorted
    have less := all y (List.mem_cons_self)
    obtain ⟨left,body⟩ := fit_sign D y ys rest
    by_cases same:D x=D y
    · simp only [fit,same,if_true]
      constructor
      · intro a ax; exact left a (ax.trans less.le)
      · intro a ha; rcases List.mem_cons.mp ha with rfl|inside
        · exact same ▸ left a less.le
        · exact body a inside
    · simp only [fit,same,if_false,eval_mul,eval_sub,eval_X,eval_C]
      have left' (a:ℝ) (ax:a≤x) : strictLabel (D x) ((a-(x+y)/2)*(fit D (y::ys)).eval a) :=
        strict_flip (left a (ax.trans less.le)) (by linarith) same
      refine ⟨left',?_⟩
      intro a ha; rcases List.mem_cons.mp ha with eq|inside
      · subst a; exact left' x (le_refl _)
      · have ahead : y≤a := by
          rcases List.mem_cons.mp inside with rfl|later
          · rfl
          · exact ((List.pairwise_cons.mp rest).1 a later).le
        exact strict_pos (body a inside) (by linarith)
termination_by xs.length

theorem decoder_polynomial (D:ℝ→Bool) (xs:List ℝ) (sorted:xs.Pairwise (·<·)) :
    ∃P:Polynomial ℝ,P.natDegree≤switches D xs ∧ ∀v∈xs,strictLabel (D v) (P.eval v) := by
  refine ⟨fit D xs,fit_degree D xs,?_⟩
  cases xs with
  | nil => simp
  | cons x xs => exact (fit_sign D x xs sorted).2

end Paper7.ReadoutSwitches

#print axioms Paper7.ReadoutSwitches.decoder_polynomial
