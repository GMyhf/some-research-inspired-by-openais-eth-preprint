import Paper7.CircuitOracleCompactMemoryReads

namespace Paper7.CircuitLanguages.Relativized.CompactMemory
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords PermissionUniversalPascal
variable {k B : ℕ} {raw m : ℤ→Bool} {N : Term k} {v : Fin k→ℕ}

theorem high_bit (q : ℕ) (positive:q≠0):q.testBit q.log2=true:=by
  let p:=2^q.log2
  have pos:0<p:=Nat.two_pow_pos _
  have lo:p≤q:=Nat.log2_self_le positive
  have hi:q<p*2:=by simpa only [p,Nat.pow_succ] using Nat.lt_log2_self (n:=q)
  have div_:q/p=1:=by
    have a:1≤q/p:=(Nat.le_div_iff_mul_le pos).mpr (by simpa only [Nat.one_mul] using lo)
    have b:q/p<2:=(Nat.div_lt_iff_lt_mul pos).mpr (by simpa only [Nat.mul_comm] using hi)
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq];change decide (q/p%2=1)=true;rw [div_];rfl

def atLeast (x y : Term k) (yes : Formula k):Formula k:=.branch (y.minus x) (.constant 0) yes (.fixed false)
theorem atLeast_value (x y : Term k) (yes : Formula k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (atLeast x y yes).value v m=true↔y.eval v≤x.eval v ∧ yes.value v m=true:=by
  rw [atLeast,UniformTableau.branch_value]
  change (if y.eval v-x.eval v=0 then yes.value v m else false)=true↔_
  by_cases h:y.eval v≤x.eval v
  · rw [if_pos (by omega)];simp [h]
  · rw [if_neg (by omega)];simp [h]

def activeDigit (N q d : Term k):Formula k:=.any (inc (width N))
  (atLeast (index_ k) d.up ((publicWord N.up q.up).bit (index_ k)))
theorem active_iff (H:Ready raw m (N.eval v) B) (q d : Term k) (pos:q.eval v≠0) (qn:q.eval v≤bits (N.eval v)):
    (activeDigit N q d).value v m=true↔d.eval v<(q.eval v).log2+1:=by
  have each (j : ℕ) (jl:j<bits (N.eval v)+1):
      (atLeast (index_ k) d.up ((publicWord N.up q.up).bit (index_ k))).value (extend v j) m=true↔d.eval v≤j ∧ (q.eval v).testBit j=true:=by
    have idx:(index_ k).eval (extend v j)=j:=by simp [index_,Term.eval,extend]
    have env_:Ready raw m (N.up.eval (extend v j)) B:=by simpa only [Term.lifted] using H
    rw [atLeast_value,public_value env_ _ _ (by rw [Term.lifted,Term.lifted];omega) (by rw [idx,Term.lifted];omega),idx,Term.lifted,Term.lifted]
  simp only [activeDigit,Formula.any_value,List.any_eq_true,List.mem_range,inc_eval,(layout N v).2.2.2.1]
  constructor
  · rintro ⟨j,lt,valid⟩;obtain ⟨low,bit⟩:=(each j lt).mp valid
    by_contra bad
    have mx:(q.eval v).log2+1≤j:=by omega
    have hi:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.lt_log2_self (n:=q.eval v)) (Nat.pow_le_pow_right (by decide:0<2) mx))
    exact Bool.noConfusion (hi.symm.trans bit)
  · intro lo
    have top:(q.eval v).log2<bits (N.eval v)+1:=Nat.lt_succ_of_le ((Nat.log2_le_self _).trans qn)
    exact ⟨(q.eval v).log2,top,(each _ top).mpr ⟨by omega,high_bit _ pos⟩⟩
end Paper7.CircuitLanguages.Relativized.CompactMemory
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.active_iff

