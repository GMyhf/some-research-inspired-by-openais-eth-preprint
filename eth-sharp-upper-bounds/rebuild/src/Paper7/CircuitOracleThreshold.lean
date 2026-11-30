import Paper7.CircuitOracleBinomial

/-! An explicit large-size regime in the original bit parameters. The
two transcript contributions together occupy strictly less than the
full hidden-table space. Division in the log budget is rounded up. -/

namespace Paper7.CircuitLanguages.Hidden
open scoped BigOperators

private theorem linear_quarter (m : ℕ) (large : 32≤m) : 128*(4*m+3)≤2^m := by
  induction m, large using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

theorem log_slack (w T : ℕ) (wide : 128≤w) (budget : T≤2^(w/4+1)) :
    4*(16*w*T)≤2^(w/2) := by
  have space := linear_quarter (w/4) (by omega)
  have small : 128*w≤2^(w/4) := by omega
  have b := Nat.mul_le_mul_left (64*w) budget
  rw [pow_succ] at b
  have product := Nat.mul_le_mul_right (2^(w/4)) small
  have last : 2^(w/4)*2^(w/4)≤2^(w/2) := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_trans _ (product.trans last)
  nlinarith only [b]

theorem failing_table {S : Type} {N w B T : ℕ} (E : Experiment S N (2^w) B)
    (wide : 128≤w) (rows : 16*w≤N) (advice : 128*B≤N) (positive : 1≤T)
    (budget : T≤2^(w/4+1)) :
    ∃u:World N (2^w),∀b:Flags B,E.run.output (E.run.raw (E.start b) (mark u) (N*T))≠u.1 := by
  let j := N/(8*w)
  have denominator : 0<8*w := by omega
  have jp : 1≤j := (Nat.le_div_iff_mul_le denominator).mpr (by omega)
  have jN : j≤N := Nat.div_le_self .. 
  have lower : 8*w*j≤N := by
    dsimp [j]
    exact Nat.mul_div_le N (8*w)
  have upper : N≤16*w*j := by
    have rest := Nat.mod_lt N denominator
    have decomposition := Nat.mod_add_div N (8*w)
    have mulj := Nat.mul_le_mul_left (8*w) jp
    change N≤16*w*(N/(8*w))
    dsimp [j] at mulj
    nlinarith only [rest,decomposition,mulj]
  have enough : j≤N*T := jN.trans (by simpa using Nat.mul_le_mul_left N positive)
  have cap : N*T≤(16*w*T)*j := by
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right T upper
  obtain ⟨low,high⟩ := binomial_bounds (N*T) j (16*w*T) enough (by have h := Nat.mul_pos (show 0<16*w by omega) (show 0<T by omega); omega) cap
  have power := Nat.pow_le_pow_left (log_slack w T wide budget) j
  rw [←pow_mul] at power
  have small := low.trans power
  have single := high.trans power
  have half : 2*(w/2)*j≤w*j := Nat.mul_le_mul_right j (by omega)
  have wj : w≤w*j := by simpa using Nat.mul_le_mul_left w jp
  have a : B+(w/2)*j+2≤N := by
    nlinarith only [advice,lower,half,wj,wide]
  have b : B+(w/2)*j+2≤w*j := by
    nlinarith only [advice,upper,half,wj,wide]
  have low' := Nat.mul_le_mul_right ((2^w)^N) (Nat.mul_le_mul_left (2^B) small)
  have high' := Nat.mul_le_mul_left (2^N) (Nat.mul_le_mul_left (2^B)
    (Nat.mul_le_mul_right ((2^w)^(N-j)) single))
  apply E.bad_world (N*T) j
  let total := 2^N*(2^w)^N
  have d1 : 2*(2^B*2^((w/2)*j)*(2^w)^N)<total := by
    dsimp [total]
    rw [←Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    rw [←pow_add,show 2*2^(B+w/2*j)=2^(B+w/2*j+1) by rw [pow_succ,Nat.mul_comm]]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have d2 : 2*(2^N*(2^B*(2^((w/2)*j)*(2^w)^(N-j))))<total := by
    have ex : w*N=w*(N-j)+w*j := by rw [←Nat.mul_add,Nat.sub_add_cancel jN]
    have strict : 1+N+(B+((w/2)*j+w*(N-j)))<N+w*N := by omega
    dsimp [total]
    simp only [←pow_mul,←pow_add]
    calc
      _ = 2^(N+(B+((w/2)*j+w*(N-j)))+1) := by rw [pow_succ,Nat.mul_comm]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  change _ < total
  omega

end Paper7.CircuitLanguages.Hidden
#print axioms Paper7.CircuitLanguages.Hidden.failing_table
