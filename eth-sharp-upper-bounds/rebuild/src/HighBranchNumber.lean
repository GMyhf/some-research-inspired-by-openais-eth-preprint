import HighBranchCount

namespace SharpETH.HighLaunch
open SharpETH.Compact
set_option autoImplicit false
set_option warningAsError true

inductive Kind
  | descend
  | call
  deriving DecidableEq

/-- Proof-side count of leaf callback invocations; the walk's production
state does not store this list. -/
def callSites : ℕ → ℕ
  | 0 => 1
  | k+1 => callSites k + callSites k

theorem callSites_exact (k : ℕ) : callSites k = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [callSites,ih,pow_succ]; omega

theorem high_calls_bound (q : Query) (deg : Fin q.n → ℕ) (A k : ℕ)
    (pos : 0<A) (hk : 0<k) (mean : (∑ i,deg i)≤A*q.n)
    (isHigh : q.H = Finset.univ.filter (fun i=>A*k<deg i)) :
    callSites q.H.card ≤ 2^(q.n/k) := by
  have le := high_branch_count_bound q deg A k pos mean isHigh
  rw [callSites_exact]
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hk).2 le)

#print axioms callSites_exact
#print axioms high_calls_bound
end SharpETH.HighLaunch
