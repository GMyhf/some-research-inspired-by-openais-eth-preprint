import Paper7.NativeIntegerCRTStep

/-! Descending Horner evaluation of the original whole coefficient vector. -/
namespace Paper7.NativePrimeHorner

def state (q g:ℕ) (c:ℕ→ℕ) (len:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>(state q g c len i*g+c (len-1-i))%q

theorem state_small (q g:ℕ) (c:ℕ→ℕ) (len:ℕ) (pos:0<q) (i:ℕ):state q g c len i<q:=by
  cases i with
  | zero=>exact pos
  | succ i=>exact Nat.mod_lt _ pos

def polynomial (g:ℕ) (c:ℕ→ℕ) (len:ℕ):ℕ:=∑j∈Finset.range len,c j*g^j

theorem state_shift (q g:ℕ) (c:ℕ→ℕ) (len i:ℕ) (within:i≤len):
    state q g c (len+1) i=state q g (fun j=>c (j+1)) len i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [state,state,ih (by omega)]
    have index_:len+1-1-i=(len-1-i)+1:=by omega
    rw [index_]

theorem polynomial_tail (g:ℕ) (c:ℕ→ℕ) (len:ℕ):
    polynomial g c (len+1)=polynomial g (fun j=>c (j+1)) len*g+c 0:=by
  rw [polynomial,Finset.sum_range_succ']
  simp only [pow_zero,mul_one,polynomial]
  rw [Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_succ]
  ring

theorem evaluated (q g:ℕ) (c:ℕ→ℕ) (len:ℕ):
    state q g c len len=polynomial g c len%q:=by
  induction len generalizing c with
  | zero=>simp [state,polynomial]
  | succ len ih=>
    rw [state,state_shift q g c len len le_rfl,ih,polynomial_tail]
    have index_:len+1-1-len=0:=by omega
    rw [index_]
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

end Paper7.NativePrimeHorner
#print axioms Paper7.NativePrimeHorner.evaluated
