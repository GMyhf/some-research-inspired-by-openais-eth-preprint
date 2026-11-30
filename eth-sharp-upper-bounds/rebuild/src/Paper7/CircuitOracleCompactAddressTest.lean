import Paper7.CircuitOracleCompactCarryFormula

namespace Paper7.CircuitLanguages.Relativized.CompactNumbers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Preparation.ResidueVerdict
open CompactWords
open scoped Classical

def sumBit (x y : Reader k) (j : Term k):Formula k:=
  Formula.binary (· ^^ ·) (x.bit j) (Formula.binary (· ^^ ·) (y.bit j) (carried x y j))
def equalSum (z x y : Reader k) (B : Term k):Formula k:=
  every B (Formula.binary (· == ·) (z.up.bit (index_ k)) (sumBit x.up y.up (index_ k)))
def Reads (s : Reader k) (v : Fin k→ℕ) (m : ℤ→Bool) (B a : ℕ):Prop:=
  ∀i<B,s.see v m i=a.testBit i
theorem reads_up (s : Reader k) (v : Fin k→ℕ) (m : ℤ→Bool) (h B a : ℕ):
    Reads s.up (extend v h) m B a↔Reads s v m B a:=by simp only [Reads,Reader.lifted]

theorem sum_value (x y : Reader k) (j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (B a b : ℕ)
    (ax:Reads x v m B a) (by_:Reads y v m B b) (hj:j.eval v<B):
    (sumBit x y j).value v m=(a+b).testBit (j.eval v):=by
  have iff_:Carries (x.see v m) (y.see v m) (j.eval v)↔Carries a.testBit b.testBit (j.eval v):=by
    constructor <;>rintro ⟨l,lt,hx,hy,prop_⟩
    · exact ⟨l,lt,(ax l (lt.trans hj)).symm.trans hx,(by_ l (lt.trans hj)).symm.trans hy,fun i hi hli=>by
        simpa only [ax i (hi.trans hj),by_ i (hi.trans hj)] using prop_ i hi hli⟩
    · exact ⟨l,lt,(ax l (lt.trans hj)).trans hx,(by_ l (lt.trans hj)).trans hy,fun i hi hli=>by
        simpa only [ax i (hi.trans hj),by_ i (hi.trans hj)] using prop_ i hi hli⟩
  have carry:(carried x y j).value v m=decide (Carries a.testBit b.testBit (j.eval v)):=by
    apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq];exact (carried_iff ..).trans iff_
  rw [sumBit,Formula.binary_value,Formula.binary_value,Reader.read,Reader.read,ax _ hj,by_ _ hj,carry,sum_bit a b B _ hj]

theorem matches_iff (z x y : Reader k) (B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (p a b : ℕ)
    (zp:Reads z v m (B.eval v) p) (ax:Reads x v m (B.eval v) a) (by_:Reads y v m (B.eval v) b)
    (pfit:p<2^(B.eval v)) (fit:a+b<2^(B.eval v)):
    (equalSum z x y B).value v m=true↔p=a+b:=by
  have cell(i : ℕ) (hi:i<B.eval v):
      (Formula.binary (· == ·) (z.up.bit (index_ k)) (sumBit x.up y.up (index_ k))).value (extend v i) m=true↔p.testBit i=(a+b).testBit i:=by
    have idx:(index_ k).eval (extend v i)=i:=by simp [index_,Term.eval,extend]
    rw [Formula.binary_value,Reader.read,Reader.lifted,idx,zp i hi,sum_value _ _ _ _ _ (B.eval v) a b
      ((reads_up ..).mpr ax) ((reads_up ..).mpr by_) (by rw [idx];exact hi),idx,beq_iff_eq]
  rw [equalSum,every_iff]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq;intro i
    by_cases small:i<B.eval v
    · exact (cell i small).mp (h i small)
    · have le:2^(B.eval v)≤2^i:=Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (pfit.trans_le le),Nat.testBit_lt_two_pow (fit.trans_le le)]
  · intro eq i hi;exact (cell i hi).mpr (eq ▸ rfl)

theorem matches_safe (z x y : Reader k) (B : Term k) (v : Fin k→ℕ) (K : ℕ)
    (sz:z.Fits v (B.eval v) K) (sx:x.Fits v (B.eval v) K) (sy:y.Fits v (B.eval v) K):
    (equalSum z x y B).safe v K:=by
  apply every_safe;intro i hi
  let V:=extend v i
  let D:=B.eval v
  have idx:(index_ k).eval V=i:=by simp [index_,V,Term.eval,extend]
  have hi':(index_ k).eval V<D:=idx ▸ hi
  have x_:=((x.lift_fits v i D K).mpr sx)
  have y_:=((y.lift_fits v i D K).mpr sy)
  exact ⟨z.up.protected _ V D K ((z.lift_fits ..).mpr sz) hi',
    x.up.protected _ V D K x_ hi',y.up.protected _ V D K y_ hi',carried_safe _ _ _ V D K x_ y_ hi'.le⟩

end Paper7.CircuitLanguages.Relativized.CompactNumbers
#print axioms Paper7.CircuitLanguages.Relativized.CompactNumbers.matches_iff
#print axioms Paper7.CircuitLanguages.Relativized.CompactNumbers.matches_safe



