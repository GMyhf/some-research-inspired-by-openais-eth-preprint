import Paper7.CircuitOracleCompactMemoryReads

namespace Paper7.CircuitLanguages.Relativized.CompactMemory
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords PermissionUniversalPascal
variable {k n B : ℕ} {raw m : ℤ→Bool} {N : Term k} {v : Fin k→ℕ}

theorem count_le (f : ℕ→Bool) (n : ℕ):CompactRank.count f n≤n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [CompactRank.count];cases f n <;>simp <;>omega

def ranked (N r d : Term k):Formula k:=.any (inc N) (Formula.binary (· && ·)
  (rankBit N.up r.up (index_ k)) ((publicWord N.up (index_ k)).bit d.up))

theorem ranked_value (h:Ready raw m (N.eval v) B) (r d : Term k) (rr:r.eval v≤N.eval v) (dd:d.eval v≤bits (N.eval v)):
    (ranked N r d).value v m=(CompactRank.count (flag raw B) (r.eval v)).testBit (d.eval v):=by
  let c:=CompactRank.count (flag raw B) (r.eval v)
  have cn:c≤N.eval v:=(count_le ..).trans rr
  have one (j : ℕ) (hi:j<N.eval v+1):let V:=extend v j;
      (Formula.binary (· && ·) (rankBit N.up r.up (index_ k)) ((publicWord N.up (index_ k)).bit d.up)).value V m=true ↔ c=j ∧ j.testBit (d.eval v)=true:=by
    let V:=extend v j
    have env_:Ready raw m (N.up.eval V) B:=by simpa only [V,Term.lifted] using h
    have idx:(index_ k).eval V=j:=by simp [index_,V,Term.eval,extend]
    have nv:N.up.eval V=N.eval v:=Term.lifted ..
    have rv:r.up.eval V=r.eval v:=Term.lifted ..
    have nd:(index_ k).eval V≤bits (N.up.eval V)+1:=by rw [idx,nv];unfold bits;omega
    dsimp only
    rw [Formula.binary_value,Bool.and_eq_true,rank_value env_ _ _ (by rw [nv,rv];exact rr) (by rw [nv,idx];omega),
      public_value env_ _ _ nd (by rw [nv,Term.lifted];exact dd),rv,idx,Term.lifted,decide_eq_true_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [ranked,Formula.any_value,List.any_eq_true,List.mem_range,inc_eval]
  constructor
  · rintro ⟨j,lt,yes⟩;obtain ⟨eq,bit⟩:=(one j lt).mp yes;change c.testBit _=true;simpa only [eq] using bit
  · intro bit;exact ⟨c,by omega,(one c (by omega)).mpr ⟨rfl,bit⟩⟩

def primary (N p B d : Term k):Formula k:=.any N (Formula.binary (· && ·) (flagBit N.up (index_ k))
  (Formula.binary (· && ·) (equal (index_ k) p.up B.up) (ranked N.up (index_ k) d.up)))

theorem primary_iff (h:Ready raw m (N.eval v) B) (p b d : Term k) (bb:b.eval v=B) (bn:B≤N.eval v)
    (pn:p.eval v<N.eval v) (dd:d.eval v≤bits (N.eval v)):
    (primary N p b d).value v m=true↔∃r<N.eval v,flag raw B r=true ∧ digits raw r B=digits raw (p.eval v) B ∧
      (CompactRank.count (flag raw B) r).testBit (d.eval v)=true:=by
  rw [primary,Formula.any_value,List.any_eq_true]
  simp only [List.mem_range]
  apply exists_congr;intro r
  apply and_congr_right;intro hr
  let V:=extend v r
  have H:Ready raw m (N.up.eval V) B:=by simpa only [V,Term.lifted] using h
  have nv:N.up.eval V=N.eval v:=Term.lifted ..
  have idx:(index_ k).eval V=r:=by simp [index_,V,Term.eval,extend]
  have lim (j : ℕ) (hj:j<N.eval v):(j+B+1)*3+2≤flagBase (N.eval v):=by unfold flagBase;omega
  rw [Formula.binary_value,Bool.and_eq_true,Formula.binary_value,Bool.and_eq_true,
    flag_value H _ (by rw [idx,nv];exact hr),ranked_value H _ _ (by rw [idx,nv];exact hr.le) (by rw [nv,Term.lifted];exact dd),
    equal_iff,idx,Term.lifted,Term.lifted,Term.lifted,bb,source_digits h _ _ (lim r hr),source_digits h _ _ (lim _ pn)]

end Paper7.CircuitLanguages.Relativized.CompactMemory
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.ranked_value
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.primary_iff

