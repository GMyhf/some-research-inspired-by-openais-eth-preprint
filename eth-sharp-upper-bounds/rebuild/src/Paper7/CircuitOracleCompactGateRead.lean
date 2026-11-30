import Paper7.CircuitOracleCompactPrimaryRead

namespace Paper7.CircuitLanguages.Relativized.CompactMemory
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords CompactNumbers
variable {k B : ℕ} {raw m : ℤ→Bool} {N : Term k} {v : Fin k→ℕ}

def offset (N p b j : Term k):Formula k:=equalSum (.field p b) (.field (b.plus (.constant 1)) b) (publicWord N j) b
theorem offset_iff (H:Ready raw m (N.eval v) B) (p b j : Term k) (bb:b.eval v=B) (bn:B≤N.eval v)
    (pn:p.eval v<N.eval v) (jn:j.eval v≤N.eval v) (fit:CompactWords.num raw (B+1) B+j.eval v<2^B):
    (offset N p b j).value v m=true↔CompactWords.num raw (p.eval v) B=CompactWords.num raw (B+1) B+j.eval v:=by
  have head:(b.plus (.constant 1)).eval v=B+1:=by change b.eval v+1=_;rw [bb]
  have one:=original_reads H p b (by rw [bb];unfold flagBase;omega)
  have two:=original_reads H (b.plus (.constant 1)) b (by rw [bb,head];unfold flagBase;omega)
  have three:=public_reads H j (b.eval v) (by unfold bits;omega) (by rw [bb];unfold bits;omega)
  have top:CompactWords.num raw (p.eval v) (b.eval v)<2^(b.eval v):=FiniteThreshold.number_lt _
  rw [offset,matches_iff _ _ _ _ v m _ _ _ one two three top (by rw [bb,head];exact fit),bb,head]

def gateDigit (N p b g u d : Term k):Formula k:=.any g
  (Formula.binary (· && ·) (offset N.up p.up b.up (index_ k)) ((publicWord N.up (u.up.plus (index_ k))).bit d.up))

theorem gate_value (H:Ready raw m (N.eval v) B) (p b g u d : Term k) (bb:b.eval v=B) (bn:B≤N.eval v)
    (pn:p.eval v<N.eval v) (gn:g.eval v≤N.eval v) (un:u.eval v≤N.eval v) (dd:d.eval v≤bits (N.eval v))
    (w : ℕ) (head:CompactWords.num raw (B+1) B=w) (room:w+g.eval v≤2^B):
    let a:=CompactWords.num raw (p.eval v) B
    (gateDigit N p b g u d).value v m=if w≤a ∧ a<w+g.eval v then (u.eval v+(a-w)).testBit (d.eval v) else false:=by
  let a:=CompactWords.num raw (p.eval v) B
  have pred_ (j : ℕ) (lt:j<g.eval v):let V:=extend v j;
      (Formula.binary (· && ·) (offset N.up p.up b.up (index_ k)) ((publicWord N.up (u.up.plus (index_ k))).bit d.up)).value V m=true↔
        a=w+j ∧ (u.eval v+j).testBit (d.eval v)=true:=by
    let V:=extend v j
    have env_:Ready raw m (N.up.eval V) B:=by simpa only [V,Term.lifted] using H
    have idx:(index_ k).eval V=j:=by simp [index_,V,Term.eval,extend]
    have nv:N.up.eval V=N.eval v:=Term.lifted ..
    have added:(u.up.plus (index_ k)).eval V=u.eval v+j:=by change u.up.eval V+(index_ k).eval V=_;rw [Term.lifted,idx]
    dsimp only
    rw [Formula.binary_value,Bool.and_eq_true,offset_iff env_ _ _ _ (by rw [Term.lifted];exact bb) (by rw [nv];exact bn)
      (by rw [nv,Term.lifted];exact pn) (by rw [idx,nv];omega) (by rw [head,idx];omega),
      public_value env_ _ _ (by rw [added,nv];unfold bits;omega) (by rw [nv,Term.lifted];exact dd),
      head,idx,added,Term.lifted,Term.lifted]
  have cases_:(gateDigit N p b g u d).value v m=true↔∃j<g.eval v,a=w+j ∧ (u.eval v+j).testBit (d.eval v)=true:=by
    rw [gateDigit,Formula.any_value,List.any_eq_true];simp only [List.mem_range]
    exact exists_congr (fun j=>and_congr_right (pred_ j))
  change (gateDigit N p b g u d).value v m=if w≤a ∧ a<w+g.eval v then _ else _
  by_cases yes:w≤a ∧ a<w+g.eval v
  · rw [if_pos yes];apply Bool.eq_iff_iff.mpr;rw [cases_]
    constructor
    · rintro ⟨j,_,eq,bit⟩
      have diff:a-w=j:=by omega
      change (u.eval v+(a-w)).testBit (d.eval v)=true
      simpa only [diff] using bit
    · intro h;exact ⟨a-w,by omega,by omega,h⟩
  · rw [if_neg yes,←Bool.not_eq_true,cases_];rintro ⟨j,hj,eq,_⟩;omega

end Paper7.CircuitLanguages.Relativized.CompactMemory
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.gate_value


