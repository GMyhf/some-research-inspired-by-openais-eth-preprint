import Paper7.CircuitOracleCompactWordTests

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Preparation.ResidueVerdict

def live (m : ℤ→Bool) (p : ℕ):=lane m p 0 && !lane m p 1
def named (p : Term k):=Formula.binary (fun a b=>a && !b) (readLane p 0) (readLane p 1)
theorem named_value (p : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):(named p).value v m=live m (p.eval v):=by simp only [named,live,Formula.binary_value,read]
theorem named_safe (p : Term k) (v : Fin k→ℕ) (K : ℕ) (in_:p.eval v*3+1<K):(named p).safe v K:=
  ⟨read_safe p 0 v K (by omega),read_safe p 1 v K in_⟩

def num (m : ℤ→Bool) (p B : ℕ):=FiniteThreshold.number (digits m p B)
def Fresh (m : ℤ→Bool) (B p : ℕ):Prop:=live m p=true ∧ num m p B<num m (B+1) B ∧
  ∀i<p,live m i=true→digits m i B≠digits m p B
def unique (p B : Term k):Formula k:=every p (Formula.same false
  (Formula.binary (· && ·) (named (index_ k)) (equal (index_ k) p.up B.up)))
def first (p B : Term k):Formula k:=Formula.binary (· && ·) (named p)
  (Formula.binary (· && ·) (smaller p (B.plus (.constant 1)) B) (unique p B))

theorem unique_iff (p B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (unique p B).value v m=true↔∀i<p.eval v,live m i=true→digits m i (B.eval v)≠digits m (p.eval v) (B.eval v):=by
  rw [unique,every_iff]
  have row (j : ℕ):(Formula.same false (Formula.binary (· && ·) (named (index_ k)) (equal (index_ k) p.up B.up))).value (extend v j) m=true↔
      live m j=true→digits m j (B.eval v)≠digits m (p.eval v) (B.eval v):=by
    rw [Formula.same_value,decide_eq_true_eq]
    change ((Formula.binary (· && ·) (named (index_ k)) (equal (index_ k) p.up B.up)).value (extend v j) m=false)↔_
    rw [←Bool.not_eq_true,Formula.binary_value,Bool.and_eq_true,named_value,equal_iff,Term.lifted,Term.lifted,
      show (index_ k).eval (extend v j)=j by simp [index_,Term.eval,extend]]
    tauto
  exact forall_congr' (fun j=>imp_congr_right (fun _=>row j))

theorem first_iff (p B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):(first p B).value v m=true↔Fresh m (B.eval v) (p.eval v):=by
  simp only [first,Fresh,num,Formula.binary_value,Bool.and_eq_true,named_value,less_iff,unique_iff,Term.plus,Term.eval,Bin.eval]

theorem unique_safe (p B : Term k) (v : Fin k→ℕ) (K : ℕ) (hp:(p.eval v+B.eval v)*3+2≤K):
    (unique p B).safe v K:=by
  apply every_safe;intro j hj
  apply same_safe
  constructor
  · apply named_safe; simp only [index_,Term.eval,extend,Fin.lastCases_last];omega
  · apply equal_safe <;>simp only [Term.lifted,index_,Term.eval,extend,Fin.lastCases_last] <;>omega
theorem first_safe (p B : Term k) (v : Fin k→ℕ) (K : ℕ)
    (hp:(p.eval v+B.eval v)*3+2≤K) (hb:(B.eval v+1+B.eval v)*3+2≤K):(first p B).safe v K:=by
  refine ⟨named_safe p v K (by omega),?_,unique_safe p B v K hp⟩
  exact less_safe p _ B v K hp hb
end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.first_iff
