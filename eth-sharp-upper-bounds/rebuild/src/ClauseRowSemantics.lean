import ClauseRankQuery
import BinaryTrialSemantics

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.Greedy
open scoped BigOperators

def BankContext.violated {k} (s : BankContext k) (A : Finset (Fin s.n))
    (i : Fin s.clauses.length) : Bool :=
  (s.clauses[i.val]'i.isLt).all (gate A)

def BankContext.slot {k} (s : BankContext k) (d : s.Digit) :
    Fin s.clauses.length × Bool := ⟨⟨d.val/2,d.property.2⟩,decide (d.val%2=1)⟩

theorem digit_support_parity {k} (s : BankContext k) (A : Finset (Fin s.n)) (d : s.Digit) :
    supportCount A (s.job d).supports % 2 =
      ((s.slot d).2 && s.violated A (s.slot d).1).toNat := by
  have hw : d.val/2 < 2^s.w := by
    have hl : d.val < 2^s.w*2 := by simpa only [pow_succ] using d.property.1
    omega
  have hn := digit_index_num (s.job d).d hw
  have hcodes : (s.job d).job.clause.base.codes = s.clauses[d.val/2]'d.property.2 := by
    unfold DigitClause.job ActualCanonicalAt.clause FixedClause.base
    simp only [highIndex_reverse_num]
    congr 1
  have hb : (s.job d).d.bit = (s.slot d).2 := rfl
  unfold DigitClause.supports
  rw [hb]
  cases (s.slot d).2
  · simp [supportCount]
  · simp only [Bool.true_and]
    simpa only [hcodes, BankContext.violated, BankContext.slot] using forward_semantics (s.job d).job.clause.base A

theorem row_support_sum {k} (s : BankContext k) (A : Finset (Fin s.n))
    (ds : List s.Digit) :
    supportCount A (s.rowTerms ds) % 2 =
      (ds.map (fun d => ((s.slot d).2 && s.violated A (s.slot d).1).toNat)).sum % 2 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change supportCount A ((show List (Finset (Fin s.n)) from (s.job d).supports) ++ s.rowTerms ds) % 2 = _
    have add (U V : List (Finset (Fin s.n))) :
        supportCount A (U++V) = supportCount A U + supportCount A V := by
      simp [supportCount]
    rw [add, List.map_cons, List.sum_cons, Nat.add_mod, digit_support_parity, ih]
    have bm (b : Bool) : b.toNat % 2 = b.toNat := by cases b <;> decide
    simpa only [bm] using (Nat.add_mod ((s.slot d).2 && s.violated A (s.slot d).1).toNat
      (ds.map (fun e=>((s.slot e).2 && s.violated A (s.slot e).1).toNat)).sum 2).symm

theorem row_support_pass {k p} (s : BankContext k) (A : Finset (Fin s.n))
    (f : Fin p → s.Digit) :
    supportCount A (s.rowTerms (List.ofFn f)) % 2 = 0 ↔
      rowPass (s.violated A) (fun j=>s.slot (f j)) := by
  rw [row_support_sum]
  rw [show (fun j=>s.slot (f j)) =
      coefficientTrial (fun j=>(s.slot (f j)).1) (fun j=>(s.slot (f j)).2) from rfl]
  unfold rowPass
  rw [count_as_sum, Nat.even_iff]
  rw [List.map_ofFn, List.sum_ofFn]
  have hn (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
  simp only [hn, Function.comp_apply]

#print axioms digit_support_parity
#print axioms row_support_sum
#print axioms row_support_pass
end SharpETH.GeneralSender.ClauseBank









