import T2OuterDispatchSharpRowTerms
import T2OuterDispatchBasisMenuRates

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCodeParams

def rawTermExponent (k : Nat) := 4*(k-1)+3
def rawTermBudgetCoeff (k : Nat) := 2^k * tannerDegreeCoeff k * 2^rawTermExponent k

theorem actual_sharp_row_cap_log {k : Nat} (s : GreedyPlan k)
    (n : 2≤s.table.n) (B : s.B=certifiedB k s.table.n)
    (density : s.table.clauses.length≤s.table.n*s.B) :
    s.sharpRowTermCap≤rawTermBudgetCoeff k*(Nat.clog 2 s.table.n)^rawTermExponent k := by
  let m := s.table.clauses.length
  let n0 := s.table.n
  let ℓ := senderLog n0
  let e := rawTermExponent k
  let b := Nat.clog 2 n0
  have b0 : 1≤b := by
    by_contra! h
    have hb : b=0 := by omega
    have hn := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp (show b≤0 from hb.le)
    simp only [pow_zero] at hn
    omega
  have L : ℓ≤2*b := by change b+1≤2*b; omega
  have density' : m≤n0*certifiedB k n0 := by simpa only [B] using density
  have degree' := tanner_degree_bound_polylog k n0 m density'
  have den : distanceDenom m (certifiedB k n0)≤degreeBound m (certifiedB k n0) := by
    have h : degreeBound m (certifiedB k n0)=16*distanceDenom m (certifiedB k n0)*logSize m := by
      unfold degreeBound gapDenom distanceDenom
      ring
    rw [h]
    have hℓ : 1≤logSize m := logSize_pos _
    have d := Nat.mul_le_mul_left (16*distanceDenom m (certifiedB k n0)) hℓ
    rw [Nat.mul_one] at d
    omega
  unfold GreedyPlan.sharpRowTermCap rawTermBudgetCoeff
  rw [B,max_eq_left den]
  calc
    _ ≤ 2^k*(tannerDegreeCoeff k*ℓ^e) := Nat.mul_le_mul_left _ degree'
    _ ≤ 2^k*(tannerDegreeCoeff k*(2*b)^e) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left L _))
    _ = _ := by rw [mul_pow]; ring

theorem actual_score_sharp_log_cap {k : Nat} (s : GreedyPlan k)
    (n : 2≤s.table.n) (B : s.B=certifiedB k s.table.n)
    (density : s.table.clauses.length≤s.table.n*s.B)
    (j : Fin (3*s.table.n)) (i : Fin s.limit)
    (r : List (Finset (Fin s.table.n)))
    (hr : r ∈ (withBasisScore (activeAt s j i).request (activeAt s j i).frames).rows) :
    r.length≤rawTermBudgetCoeff k*(Nat.clog 2 s.table.n)^rawTermExponent k :=
  (actual_score_sharp_row_terms s j i r hr).trans (actual_sharp_row_cap_log s n B density)

theorem actual_final_sharp_log_cap {k : Nat} (s : GreedyPlan k)
    (n : 2≤s.table.n) (B : s.B=certifiedB k s.table.n)
    (density : s.table.clauses.length≤s.table.n*s.B)
    (r : List (Finset (Fin s.table.n)))
    (hr : r ∈ (withBasisFinal s.final s.final.selectedRows).rows) :
    r.length≤rawTermBudgetCoeff k*(Nat.clog 2 s.table.n)^rawTermExponent k :=
  (actual_final_sharp_row_terms s r hr).trans (actual_sharp_row_cap_log s n B density)

#print axioms actual_sharp_row_cap_log
#print axioms actual_score_sharp_log_cap
#print axioms actual_final_sharp_log_cap
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer
