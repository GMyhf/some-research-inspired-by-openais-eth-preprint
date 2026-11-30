import Paper7.WordMultiTapeFormulaYield

namespace Paper7.CircuitLanguages.Relativized.FormulaFootprint
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree

/-- Upper bounds for every source address use only the existing public counter operations. -/
def term (e : Term d) (limits : Fin d→Term k):Term k:=match e with
  | .var i=>limits i
  | .constant c=>.constant c
  | .bin .plus a b=>(term a limits).plus (term b limits)
  | .bin .stride a b=>.bin .stride (term a limits) (term b limits)
  | .bin .minus a _=>term a limits

theorem term_bound (e : Term d) (limits : Fin d→Term k) (v : Fin k→ℕ) (x : Fin d→ℕ) (fits:∀i,x i≤(limits i).eval v):
    e.eval x≤(term e limits).eval v:=by
  induction e with
  | var i=>exact fits i
  | constant c=>rfl
  | bin op a b ih jh=>cases op with
    | plus=>exact Nat.add_le_add ih jh
    | stride=>exact Nat.mul_le_mul ih (Nat.succ_le_succ jh)
    | minus=>exact (Nat.sub_le ..).trans ih

def fence : {d : ℕ}→Formula d→(Fin d→Term k)→Term k
  | _,.bit a,l=>(term a l).plus (.constant 1)
  | _,.fixed _,_=>.constant 0
  | _,.op _ a b,l=>(fence a l).plus (fence b l)
  | _,.branch _ _ a b,l=>(fence a l).plus (fence b l)
  | _,.any n f,l=>fence f (Fin.lastCases (term n l) l)

theorem safe (F : Formula d) (limits : Fin d→Term k) (v : Fin k→ℕ) (x : Fin d→ℕ) (fits:∀i,x i≤(limits i).eval v):
    F.safe x ((fence F limits).eval v):=by
  induction F generalizing k with
  | bit a=>exact Nat.lt_succ_of_le (term_bound a limits v x fits)
  | fixed b=>trivial
  | op o a b ih jh=>
    exact ⟨(a.tree x).increase (Nat.le_add_right ..) (ih limits v x fits),
      (b.tree x).increase (Nat.le_add_left ..) (jh limits v x fits)⟩
  | branch left right a b ih jh=>
    apply UniformTableau.branch_safe
    · exact (a.tree x).increase (Nat.le_add_right ..) (ih limits v x fits)
    · exact (b.tree x).increase (Nat.le_add_left ..) (jh limits v x fits)
  | any n f ih=>
    apply (Formula.any_safe ..).mpr
    intro j hj
    apply ih (Fin.lastCases (term n limits) limits) v (extend x j)
    intro i
    cases i using Fin.lastCases with
    | last=>simpa only [extend,Fin.lastCases_last] using (hj.trans_le (term_bound n limits v x fits)).le
    | cast i=>simpa only [extend,Fin.lastCases_castSucc] using fits i

end Paper7.CircuitLanguages.Relativized.FormulaFootprint
#print axioms Paper7.CircuitLanguages.Relativized.FormulaFootprint.safe


