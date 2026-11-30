import Paper7.CircuitOracleCompactPrimaryRead

namespace Paper7.CircuitLanguages.Relativized.CompactMemory
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords CompactNumbers
open Preparation.ResidueVerdict PermissionUniversalPascal
variable {k B : ℕ} {raw m : ℤ→Bool} {N : Term k} {v : Fin k→ℕ}

/-- At a column beyond the declared old field, compare a real zero with the public high bit. -/
def extended (p b j : Term k):Formula k:=.branch (b.minus j) (.constant 0) (.fixed false) ((Reader.field p b).bit j)
theorem extended_value (p b j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (extended p b j).value v m=(CompactWords.num m (p.eval v) (b.eval v)).testBit (j.eval v):=by
  rw [extended,UniformTableau.branch_value]
  by_cases lo:j.eval v<b.eval v
  · rw [if_neg (by change b.eval v-j.eval v≠0;omega),Reader.read,field_value _ _ _ _ _ lo]
  · rw [if_pos (by change b.eval v-j.eval v=0;omega)]
    have lim:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (FiniteThreshold.number_lt (digits m (p.eval v) (b.eval v)))
      (Nat.pow_le_pow_right (by decide:0<2) (show b.eval v≤j.eval v by omega)))
    exact lim.symm

def equalPublic (N p b q : Term k):Formula k:=every (width N)
  (Formula.binary (· == ·) (extended p.up b.up (index_ k)) ((publicWord N.up q.up).bit (index_ k)))

theorem public_iff (H:Ready raw m (N.eval v) B) (p b q : Term k) (bn:b.eval v≤N.eval v)
    (qn:q.eval v≤N.eval v) (fit:(p.eval v+b.eval v+1)*3+2≤flagBase (N.eval v)):
    (equalPublic N p b q).value v m=true↔CompactWords.num raw (p.eval v) (b.eval v)=q.eval v:=by
  let L:=bits (N.eval v)
  let a:=CompactWords.num raw (p.eval v) (b.eval v)
  have src:CompactWords.num m (p.eval v) (b.eval v)=a:=source_num H _ _ fit
  have n_le:N.eval v<L:=by unfold L bits;omega
  have each (j : ℕ) (hj:j<L):
      (Formula.binary (· == ·) (extended p.up b.up (index_ k)) ((publicWord N.up q.up).bit (index_ k))).value (extend v j) m=true↔
        a.testBit j=(q.eval v).testBit j:=by
    have idx:(index_ k).eval (extend v j)=j:=by simp [index_,Term.eval,extend]
    have env_:Ready raw m (N.up.eval (extend v j)) B:=by simpa only [Term.lifted] using H
    rw [Formula.binary_value,extended_value,public_value env_ _ _ (by rw [Term.lifted,Term.lifted];unfold bits;omega)
      (by rw [idx,Term.lifted];exact hj.le),idx,Term.lifted,Term.lifted,Term.lifted,src,beq_iff_eq]
  rw [equalPublic,every_iff,(layout N v).2.2.2.1]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq;intro j
    by_cases lo:j<L
    · exact (each j lo).mp (h j lo)
    · have aj:a<2^j:=lt_of_lt_of_le (FiniteThreshold.number_lt (digits raw (p.eval v) (b.eval v)))
        (Nat.pow_le_pow_right (by decide) (by omega))
      have qj:q.eval v<2^j:=lt_of_le_of_lt (qn.trans (by omega:N.eval v≤j)) (show j<2^j from Nat.lt_two_pow_self)
      change a.testBit j=_;rw [Nat.testBit_lt_two_pow aj,Nat.testBit_lt_two_pow qj]
  · intro eq i hi;exact (each i hi).mpr (congrArg (fun x : ℕ=>x.testBit i) eq)

end Paper7.CircuitLanguages.Relativized.CompactMemory
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.public_iff


