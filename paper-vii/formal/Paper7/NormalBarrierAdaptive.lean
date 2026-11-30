import Paper7.QueryBarrier
import Mathlib.Data.Fintype.BigOperators

/-! A general adaptive *global* value-probe decision tree. Counting
the first divergence on its actual zero-input path charges every call.
Local tensor-root, point-evaluation and extension-field probes can all
instantiate the same coupling without assuming that a probe has small
support in the input table. -/

namespace Paper7.NormalBarrier.Adaptive
open scoped BigOperators

inductive Algorithm (Q K:Type*) where
  | halt (out:Bool)
  | ask (probe:Q) (next:K→Algorithm Q K)

variable {Q K H I Ω:Type*}

def evaluate (read:Q→I→K) (x:I) : Algorithm Q K→Bool
  | .halt b => b
  | .ask q next => evaluate read x (next (read q x))

def path (read:Q→I→K) (x:I) : Algorithm Q K→List Q
  | .halt _ => []
  | .ask q next => q::path read x (next (read q x))

theorem same (read:Q→I→K) (t:Algorithm Q K) (z x:I) (agree:∀q∈path read z t,read q z=read q x) :
    evaluate read z t=evaluate read x t := by
  induction t with
  | halt => rfl
  | ask q next ih =>
    have e := agree q List.mem_cons_self
    change evaluate read z (next (read q z))=evaluate read x (next (read q x))
    rw [←e]
    exact ih _ (fun p h => agree p (List.mem_cons_of_mem _ h))

def score (b:Bool) : ℝ := if b then 1 else 0

def detect [DecidableEq K] (read:Q→I→K) (z x:I) (q:Q) : ℝ := if read q x≠read q z then 1 else 0

theorem divergent_price [DecidableEq K] (read:Q→I→K) (t:Algorithm Q K) (z x:I) :
    score (evaluate read x t)-score (evaluate read z t)≤((path read z t).map (detect read z x)).sum := by
  induction t with
  | halt b => simp [evaluate,path]
  | ask q next ih =>
    have nonneg (xs:List Q) : 0≤(xs.map (detect read z x)).sum := by
      induction xs with
      | nil => simp
      | cons p l hl =>
        simp only [List.map_cons,List.sum_cons]
        exact add_nonneg (by unfold detect; split <;> norm_num) hl
    by_cases e:read q x=read q z
    · simpa [evaluate,path,detect,e] using ih (read q z)
    · have lim (a b:Bool) : score a-score b≤1 := by cases a <;> cases b <;> norm_num [score]
      change score _-score _≤(detect read z x q)+_
      rw [detect,if_pos e]
      exact (lim _ _).trans (le_add_of_nonneg_right (nonneg (path read z (next (read q z)))))

theorem path_total [Fintype H] [DecidableEq K] (read:Q→I→K) (z:I) (hard:H→I) (M:ℝ)
    (unit:∀q,(∑a:H,detect read z (hard a) q)≤M) (ps:List Q) :
    (∑a:H,(ps.map (detect read z (hard a))).sum)≤M*ps.length := by
  induction ps with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [unit p,ih]

def probability [Fintype Ω] (μ:Ω→ℝ) (read:Q→I→K) (x:I) (t:Ω→Algorithm Q K) :=
  ∑ω,μ ω*score (evaluate read x (t ω))

def expected [Fintype Ω] (μ:Ω→ℝ) (read:Q→I→K) (x:I) (t:Ω→Algorithm Q K) :=
  ∑ω,μ ω*((path read x (t ω)).length:ℝ)

theorem expected_lower [Fintype H] [Fintype Ω] [DecidableEq K] (read:Q→I→K) (z:I)
    (hard:H→I) (M ε:ℝ) (unit:∀q,(∑a:H,detect read z (hard a) q)≤M)
    (μ:Ω→ℝ) (positive:∀ω,0≤μ ω) (t:Ω→Algorithm Q K) (zero:probability μ read z t≤ε)
    (correct:∀a,1-ε≤probability μ read (hard a) t) : (1-2*ε)*Fintype.card H≤M*expected μ read z t := by
  have cert (a:H) : 1-2*ε≤∑ω,μ ω*((path read z (t ω)).map (detect read z (hard a))).sum := by
    have d := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => mul_le_mul_of_nonneg_left
      (divergent_price read (t ω) z (hard a)) (positive ω))
    simp only [mul_sub,Finset.sum_sub_distrib] at d
    have aok := correct a
    unfold probability at zero aok
    linarith only [d,zero,aok]
  have all := Finset.sum_le_sum (s := Finset.univ) (fun a _ => cert a)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at all
  rw [mul_comm,Finset.sum_comm] at all
  apply all.trans
  unfold expected
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (path_total read z hard M unit (path read z (t ω))) (positive ω)).trans_eq
  ring

end Paper7.NormalBarrier.Adaptive

#print axioms Paper7.NormalBarrier.Adaptive.expected_lower
