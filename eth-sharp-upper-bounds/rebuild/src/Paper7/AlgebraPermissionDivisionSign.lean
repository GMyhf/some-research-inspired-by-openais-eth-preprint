import Paper7.AlgebraPermissionDivisionSweep

/-! Canonical sign-magnitude representation of exact integer division,
including negative divisors and a zero numerator. -/
namespace Paper7.PermissionDivisionSign

def neg (z:ℤ):Bool:=decide (z<0)
def signBit (a b q:Bool):Bool:=(a.xor b)&&q

theorem sign_mul (d q:ℤ) (hd:d≠0):
    signBit (neg (d*q)) (neg d) (decide (0<q.natAbs))=neg q:=by
  by_cases z:q=0
  · subst q;simp [neg,signBit]
  have pos:0<q.natAbs:=Int.natAbs_pos.mpr z
  rcases lt_or_gt_of_ne hd with dneg|dpos <;> rcases lt_or_gt_of_ne z with qneg|qpos
  · have prod:=mul_pos_of_neg_of_neg dneg qneg
    simp [signBit,neg,pos,dneg,qneg,not_lt.mpr prod.le]
  · have prod:=mul_neg_of_neg_of_pos dneg qpos
    simp [signBit,neg,pos,dneg,not_lt.mpr qpos.le,prod]
  · have prod:=mul_neg_of_pos_of_neg dpos qneg
    simp [signBit,neg,pos,not_lt.mpr dpos.le,qneg,prod]
  · have prod:=mul_pos dpos qpos
    simp [signBit,neg,pos,not_lt.mpr dpos.le,not_lt.mpr qpos.le,not_lt.mpr prod.le]

theorem exact_ (x d:ℤ) (hd:d≠0) (div:d∣x):
    x.natAbs/d.natAbs=(x/d).natAbs ∧
      signBit (neg x) (neg d) (decide (0<x.natAbs/d.natAbs))=neg (x/d) ∧ x.natAbs%d.natAbs=0:=by
  have eq:(x/d).natAbs=x.natAbs/d.natAbs:=Int.natAbs_ediv_of_dvd div
  have m:d*(x/d)=x:=Int.mul_ediv_cancel' div
  refine ⟨eq.symm,?_,Nat.mod_eq_zero_of_dvd (Int.natAbs_dvd_natAbs.mpr div)⟩
  rw [←eq];simpa only [m] using sign_mul d (x/d) hd

#print axioms exact_
end Paper7.PermissionDivisionSign
