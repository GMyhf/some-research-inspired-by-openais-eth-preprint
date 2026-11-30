import BinarySparseCodeBounds

namespace ETHSharpOuter.BinaryCodeParams

/-- Exact visit counts for full nested Tanner graph and local-code search
fit under a uniform polynomial-in-parameters binary exponent.  This counts
calls, not the time of a call or the machine's tape radius. -/
theorem actual_tanner_nested_menu_bound {m B : Nat} (hm : 0<m) (hB : 0<B) :
    let d := degree m B
    let l := logSize m
    let D := degreeBound m B
    2^(d * dimension m B) * 2^dimension m B +
      2^(localRows m B * d) * 2^d ≤ 2^((D+1)*(D+l+1)+1) := by
  intro d l D
  have hd : d ≤ D := degree_le_bound m B
  have hx : dimension m B ≤ l := (dimension_lt_logSize hm hB).le
  have hr : localRows m B ≤ d+1 := by
    unfold localRows BinaryLocal.localCount
    exact Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) 1
  have hg : d * dimension m B + dimension m B ≤ (D+1)*(D+l+1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul (Nat.succ_le_succ hd) (by omega)
  have hL : localRows m B * d + d ≤ (D+1)*(D+l+1) := by
    calc
      _ = (localRows m B+1)*d := by rw [Nat.add_mul, Nat.one_mul]
      _ = d*(localRows m B+1) := Nat.mul_comm _ _
      _ ≤ (D+1)*(D+l+1) := by
        by_cases h : l=0
        · exact (Nat.ne_of_gt (logSize_pos m) h).elim
        · exact Nat.mul_le_mul (by omega) (by omega)
  rw [← pow_add, ← pow_add, pow_succ]
  have hpow (a b : Nat) (h : a ≤ b) : (2 : Nat)^a ≤ 2^b :=
    Nat.pow_le_pow_right (by decide : 0 < 2) h
  have a := hpow _ _ hg
  have b := hpow _ _ hL
  omega

#print axioms actual_tanner_nested_menu_bound
end ETHSharpOuter.BinaryCodeParams
