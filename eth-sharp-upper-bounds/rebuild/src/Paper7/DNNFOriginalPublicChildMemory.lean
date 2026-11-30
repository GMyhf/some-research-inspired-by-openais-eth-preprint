import Paper7.DNNFOriginalPublicAbsoluteTime
import Paper7.DNNFOriginalPublicNodeGrid
import Paper7.DNNFOriginalPublicOriginLogic

/-! One-hot stack entries occupy successive complete time slices.
Only the two arity flags are read from below the stack base. Every
read of the old stack is guarded at its finite represented height. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute.Bank
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Formula
open Origins.Memory (inc dec zero width levels addr previous)
open Origins.Operand (eqBit equality)

def memory (old : ℤ→Bool) (b N : ℕ) (f : ℕ→Arity):=
  Cuboid.view old b (N+2) (N+1) (lane f)

def slot (base t : Term d) (j : ℕ):=(base.plus (t.times (.constant 4))).plus (.constant j)
def flag (base t : Term d) (j : ℕ):Formula d:=.bit (slot base t j)

structure Source (old : ℤ→Bool) (base b N : ℕ) (f : ℕ→Arity) : Prop where
  room : base+N*4≤b
  atom : ∀i<N,old (base+i*4:ℕ)=decide (f i=.atom)
  binary : ∀i<N,old (base+i*4+3:ℕ)=decide (f i=.binary)

theorem prior (b N t h j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Arity) (di dj : ℕ)
    (ht:t.eval v≤N.eval v) (hj:j.eval v<N.eval v+1):
    (previous b N t h j).Yields v (memory old (b.eval v) (N.eval v) f) (addr (b.eval v) (N.eval v) (t.eval v+1) di dj)
      (lane f (t.eval v) (h.eval v) (j.eval v)):=by
  apply branch_yields
  · intro hle
    change h.eval v-(N.eval v+1)=0 at hle
    have hh:h.eval v<N.eval v+2:=by omega
    apply bit_yields
    · rw [Cuboid.operand_value];exact Cuboid.before_next _ _ _ _ _ _ _ _ hh hj
    · rw [Cuboid.operand_value];exact Cuboid.view_cell old _ _ _ _ _ _ _ hh hj
  · intro hlo
    change h.eval v-(N.eval v+1)≠0 at hlo
    rw [no_lane f _ _ _ (by omega)]
    exact fixed_yields ..

theorem flag_at (base b N t : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Arity) (input : Source old (base.eval v) (b.eval v) (N.eval v) f)
    (ht:t.eval v<N.eval v) (d0 : ℕ) (high:b.eval v≤d0) (j : ℕ) (hj:j<4) (bit : Bool)
    (value_:old (base.eval v+t.eval v*4+j:ℕ)=bit):
    (flag base t j).Yields v (memory old (b.eval v) (N.eval v) f) d0 bit:=by
  have lower:base.eval v+t.eval v*4+j<b.eval v:=by have :=input.room;omega
  have at_:(slot base t j).eval v=base.eval v+t.eval v*4+j:=by simp only [slot,Term.plus,Term.eval,Bin.eval,Term.times_value]
  apply bit_yields
  · exact at_ ▸ lower.trans_le high
  · rw [at_]
    exact (Cuboid.view_before old (b.eval v) (N.eval v+2) (N.eval v+1) (lane f) _ lower).symm.trans value_

def deeper (base b N t h j : Term d):Formula d:=
  .choose (flag base t 0) (previous b N t (dec h) j)
    (.choose (flag base t 3) (previous b N t (inc h) j) (previous b N t h j))
def updated (base b N t h j : Term d):Formula d:=.branch h zero (eqBit t j) (deeper base b N t h j)

theorem step_value (base b N t h j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Arity)
    (input:Source old (base.eval v) (b.eval v) (N.eval v) f) (ht:t.eval v<N.eval v) (hj:j.eval v<N.eval v+1):
    (updated base b N t h j).Yields v (memory old (b.eval v) (N.eval v) f) (addr (b.eval v) (N.eval v) (t.eval v+1) (h.eval v) (j.eval v))
      (lane f (t.eval v+1) (h.eval v) (j.eval v)):=by
  let dst:=addr (b.eval v) (N.eval v) (t.eval v+1) (h.eval v) (j.eval v)
  have high:b.eval v≤dst:=by unfold dst addr Cuboid.index;omega
  have atom:=flag_at base b N t v old f input ht dst high 0 (by decide) _ (input.atom _ ht)
  have join:=flag_at base b N t v old f input ht dst high 3 (by decide) _ (input.binary _ ht)
  have old_:=fun (z : Term d)=>prior b N t z j v old f (h.eval v) (j.eval v) ht.le hj
  have deep:=choose_yields _ _ _ atom (old_ (dec h)) (choose_yields _ _ _ join (old_ (inc h)) (old_ h))
  rw [next_lane]
  apply branch_yields
  · intro same;change h.eval v=0 at same;rw [if_pos same];exact equality t j v _ _
  · intro diff;change h.eval v≠0 at diff;rw [if_neg diff]
    have disj:(dec h).eval v=h.eval v-1:=rfl
    have conj:(inc h).eval v=h.eval v+1:=rfl
    cases kind:f (t.eval v) <;> simpa only [kind,decide_true,decide_false,Bool.true_eq_false,reduceCtorEq,
      Bool.false_eq_true,if_true,if_false,disj,conj,pop,Nat.zero_add,show 1+(h.eval v-1)=h.eval v from by omega,
      show 2+(h.eval v-1)=h.eval v+1 from by omega] using deep

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute.Bank
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute.Bank.step_value
