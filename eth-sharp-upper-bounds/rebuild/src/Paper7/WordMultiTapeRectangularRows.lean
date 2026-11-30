import Paper7.WordMultiTapeWindowedRows

/-! A uniformly generated rectangular list of jobs writes disjoint
persistent windows in lexicographic order. Zero dimensions and
zero-length physical windows are included. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree.Windowed
open Interpreter CounterCode.Stmt.Emitter

theorem rectangle (f : ℕ→ℕ→List Row) (n m : ℕ) (base : ℕ→ℕ) (mono : Monotone base)
    (P : ℕ→ℕ→(ℤ→Bool)→Prop) (original : ℤ→Bool)
    (stable : ∀i<n,∀j<m,∀x y,agree (base (i*m+j+1)) x y→P i j y→P i j x)
    (write : ∀i<n,∀j<m,∀old,agree (base 0) old original→let out:=rows 0 old (f i j);agree (base (i*m+j)) out old ∧ P i j out):
    let out:=rows 0 original (batch (fun i=>batch (f i) m) n)
    agree (base 0) out original ∧ ∀i<n,∀j<m,P i j out:=by
  have outer : Monotone (fun i=>base (i*m)):=fun _ _ h=>mono (Nat.mul_le_mul_right _ h)
  have total:=sweep (fun i=>batch (f i) m) n (fun i=>base (i*m)) outer (fun i out=>∀j<m,P i j out) original (by
    intro i hi x y kept prior j hj
    apply stable i hi j hj x y _ (prior j hj)
    have step:i*m+j+1≤(i+1)*m:=by rw [Nat.succ_mul];omega
    exact fun k hk=>kept k (hk.trans_le (mono step))) (by
    intro i hi mid kept
    have floor_:base 0≤base (i*m):=mono (Nat.zero_le _)
    have inner:Monotone (fun j=>base (i*m+j)):=fun _ _ h=>mono (Nat.add_le_add_left h _)
    have result_:=sweep (f i) m (fun j=>base (i*m+j)) inner (P i) mid (by
      intro j hj x y holds present
      apply stable i hi j hj x y _ present
      simpa only [Nat.add_assoc] using holds) (by
      intro j hj x holds
      apply write i hi j hj x
      intro k hk
      have small:k<base (i*m+0):=by simpa only [Nat.add_zero] using hk.trans_le floor_
      exact (holds k small).trans (kept k (by simpa only [Nat.zero_mul] using hk)))
    simpa only [Nat.add_zero] using result_)
  simpa only [Nat.zero_mul] using total

end Paper7.WordSimulation.MultiTape.BooleanTree.Windowed
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.Windowed.rectangle
