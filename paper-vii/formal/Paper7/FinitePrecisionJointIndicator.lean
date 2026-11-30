import Paper7.FinitePrecisionPeriodicPolynomial
import Mathlib.Algebra.MvPolynomial.Rename

/-! One polynomial selects a full joint low-residue class; all coordinates
may be correlated. The values are integral on the entire ambient ring. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu NativeCauchy PromisePrecision FinitePrecision
open scoped BigOperators

variable {I S : Type} [Fintype I]

theorem joint_indicator (raw : I→S→Base) (c q : ℕ) (hq : 0<q) (t : I→Word c) :
    ∃P : MvPolynomial I ℚ,P.totalDegree ≤ Fintype.card I*(2^c*q) ∧
      ∃v : S→Base,(∀s,eval (fun i=>rationalMap (raw i s)) P=rationalMap (v s)) ∧
        (∀s,reduce q (v s)=if (∀i,reduce c (raw i s)=t i) then 1 else 0) := by
  classical
  choose Q hQ v ev rv using fun b : Word c=>periodic_integral c q hq (fun z=>if z=b then 1 else 0)
  let P : MvPolynomial I ℚ := ∏i,rename (fun _ : Unit=>i) (Q (t i))
  refine ⟨P,?_,fun s=>∏i,v (t i) (raw i s),?_,?_⟩
  · apply (totalDegree_finset_prod _ _).trans
    calc
      _ ≤ ∑_i : I,2^c*q := Finset.sum_le_sum fun i _=>
        (totalDegree_rename_le _ _).trans ((hQ (t i)).trans (Nat.sub_le _ _))
      _ = _ := by simp
  · intro s
    simp only [P,map_prod,eval_rename,Function.comp_def,ev]
  · intro s
    rw [map_prod]
    simp only [rv]
    by_cases hs : ∀i,reduce c (raw i s)=t i
    · simp [hs]
    · rw [if_neg hs]
      push_neg at hs
      obtain ⟨i,hi⟩ := hs
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

#print axioms joint_indicator

end Paper7.CorrelatedDegree
