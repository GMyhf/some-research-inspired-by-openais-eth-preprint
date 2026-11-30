import Paper7.QuadraticVerifierPhysicalGateCoefficients
import Paper7.QuadraticVerifierPhysicalGateCache

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

structure Source.Cached (s : Source w g) (m : ℤ→Bool) (top base : ℕ):Prop where
  bound : base+(SelectedIndex.count s.cut+1)*((s.dimension+1)*(s.dimension+1))≤top
  at_ : ∀r : Fin (SelectedIndex.count s.cut+1),∀i<s.dimension+1,∀j<s.dimension+1,
    m (base+r.val*((s.dimension+1)*(s.dimension+1))+i*(s.dimension+1)+j:ℕ)=s.probeBit r.val i j

def cacheByte (N base r i j : Term k):Formula k:=
  let H:=N.plus (.constant 1)
  .bit (numbered (labelBase base (H.times H) r) H i j)

theorem stored (N base r i j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (top : ℕ) (s : Source w g)
    (record : s.Cached m top (base.eval v)) (dim : N.eval v=s.dimension) (row : Fin (SelectedIndex.count s.cut+1))
    (eq_ : r.eval v=row.val) (x : i.eval v≤s.dimension) (y : j.eval v≤s.dimension):
    (cacheByte N base r i j).Yields v m top (s.probeBit row.val (i.eval v) (j.eval v)):=by
  let H:=N.plus (.constant 1);let p:=numbered (labelBase base (H.times H) r) H i j
  have addr:p.eval v=base.eval v+row.val*((s.dimension+1)*(s.dimension+1))+i.eval v*(s.dimension+1)+j.eval v:=by
    simp only [p,numbered_value,labelBase_value,H,Term.times_value,Term.plus,Term.eval,Bin.eval,dim,eq_]
  have pos:=within 0 (s.dimension+1) (s.dimension+1) (i.eval v) (j.eval v) (Nat.lt_succ_of_le x) (Nat.lt_succ_of_le y)
  simp only [Nat.zero_add] at pos
  have high:=within (base.eval v) (SelectedIndex.count s.cut+1) ((s.dimension+1)*(s.dimension+1)) row.val
    (i.eval v*(s.dimension+1)+j.eval v) row.isLt pos
  exact bit_yields p v m (by rw [addr];apply lt_of_lt_of_le _ record.bound;simpa only [Nat.add_assoc] using high)
    (addr ▸ record.at_ row _ (Nat.lt_succ_of_le x) _ (Nat.lt_succ_of_le y))

def cx (N p r : Term k):=cacheByte N p r N N
def lx (N p r i : Term k):=binary (· ^^ ·) (cacheByte N p r i N) (cx N p r)
def qx (N p r i j : Term k):=whenLT i j
  (binary (· ^^ ·) (binary (· ^^ ·) (binary (· ^^ ·) (cacheByte N p r i j) (cacheByte N p r i N)) (cacheByte N p r j N)) (cx N p r)) (.fixed false)

theorem const_read (N p r : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (top : ℕ) (s : Source w g)
    (rec_ : s.Cached m top (p.eval v)) (dim : N.eval v=s.dimension) (R : Fin (SelectedIndex.count s.cut+1)) (eq_ : r.eval v=R.val):
    (cx N p r).Yields v m top (Tape.bit (s.polynomial R).c):=by
  rw [s.constSample];simpa only [dim] using stored N p r N N v m top s rec_ dim R eq_ dim.le dim.le

theorem linear_read (N p r i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (top : ℕ) (s : Source w g)
    (rec_ : s.Cached m top (p.eval v)) (dim : N.eval v=s.dimension) (R : Fin (SelectedIndex.count s.cut+1)) (eq_ : r.eval v=R.val)
    (I : Fin s.dimension) (e : i.eval v=I.val):(lx N p r i).Yields v m top (Tape.bit ((s.polynomial R).l I)):=by
  rw [s.linSample];apply binary_results
  · simpa only [e,dim] using stored N p r i N v m top s rec_ dim R eq_ (e ▸ I.isLt.le) dim.le
  · simpa only [dim] using stored N p r N N v m top s rec_ dim R eq_ dim.le dim.le

theorem quad_read (N p r i j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (top : ℕ) (s : Source w g)
    (rec_ : s.Cached m top (p.eval v)) (dim : N.eval v=s.dimension) (R : Fin (SelectedIndex.count s.cut+1)) (eq_ : r.eval v=R.val)
    (I J : Fin s.dimension) (e : i.eval v=I.val) (f : j.eval v=J.val):(qx N p r i j).Yields v m top (Tape.bit ((s.polynomial R).q I J)):=by
  rw [s.quadSample,←e,←f]
  apply lift_lt
  · apply binary_results
    · apply binary_results
      · apply binary_results
        · exact stored N p r i j v m top s rec_ dim R eq_ (e ▸ I.isLt.le) (f ▸ J.isLt.le)
        · simpa only [dim] using stored N p r i N v m top s rec_ dim R eq_ (e ▸ I.isLt.le) dim.le
      · simpa only [dim] using stored N p r j N v m top s rec_ dim R eq_ (f ▸ J.isLt.le) dim.le
    · simpa only [dim] using stored N p r N N v m top s rec_ dim R eq_ dim.le dim.le
  · exact fixed_yields ..

def coefficient (N p r j : Term k):=serialize N j (cx N p r) (lx N.up p.up r.up (last k))
   (qx N.up.up p.up.up r.up.up (last k).up (last (k+1)))

theorem coefficient_value (N p r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (top : ℕ) (s : Source w g)
    (rec_ : s.Cached m top (p.eval v)) (dim : N.eval v=s.dimension) (R : Fin (SelectedIndex.count s.cut+1)) (eq_ : r.eval v=R.val)
    (inside : j.eval v<polyCells s.dimension):(coefficient N p r j).Yields v m top (Tape.atCell (s.polynomial R) (j.eval v)):=by
  apply serialized N j _ _ _ v m top _ dim inside
  · exact const_read N p r v m top s rec_ dim R eq_
  · intro i;apply linear_read _ _ _ _ _ m top s _ _ R _ i <;>simp only [Term.lifted,last_value,rec_,dim,eq_]
  · intro i z;apply quad_read _ _ _ _ _ _ m top s _ _ R _ i z <;>simp only [Term.lifted,last_value,rec_,dim,eq_]

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.coefficient_value
