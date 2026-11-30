import Paper7.QuadraticVerifierPhysicalPolicyRead
import Paper7.QuadraticVerifierPhysicalGateCheck

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Preparation ResidueVerdict
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

def join (b : Term k) (f : Bool→Bool→Bool) (A B : Family k):Family k:=.seq A (.seq B (combine b f))
theorem joined (N : ℕ) (b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (fits : N≤b.eval v)
    (f : Bool→Bool→Bool) (A B : Family k) (x y : Bool) (h : Works N A b v m x) (q : Works N B (next b) v m y):
    Works N (join b f A B) b v m (f x y):=by
  intro raw before
  let X:=rows 0 raw (A.rows v);let Y:=rows 0 X (B.rows v)
  obtain ⟨value_,prior⟩:=h raw before
  obtain ⟨bit,keep⟩:=q X (fun i hi=>(prior i (by omega)).trans (before i hi))
  have X':Y (b.eval v)=x:=(keep _ (by change b.eval v<b.eval v+1;omega)).trans value_
  have Y':Y ((next b).eval v)=y:=bit
  obtain ⟨value,old⟩:=singleton b (next b) b f v Y
  simp only [join,Family.rows,rows_append]
  exact ⟨value.trans (by rw [X',Y']),fun i hi=>(old i hi).trans ((keep i (by change i<b.eval v+1;omega)).trans (prior i hi))⟩

def operand (a : Term k):=a.plus (.constant 6)
def label (W i j : Term k):=W.plus (j.minus (next i))
def enabled (a i j : Term k):Formula k:=binary (· && ·) (whenLT i j (.fixed true) (.fixed false)) (.bit a)
def edge (N W B a i j h : Term k):Family k:=
  let dst:=next h;let name_:=label W i j;let l:=operand a
  both h ((enabled a i j).source h) (join dst (· || ·) (ResidueDeclared.code N name_ l B dst)
    (ResidueDeclared.code N name_ (l.plus B) B (next dst)))

theorem recognized_edge (N W B a i j h : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (r : Record)
    (data_ : Read m (a.eval v) (B.eval v) r) (fit:a.eval v+6+B.eval v+B.eval v≤N.eval v)
    (nums:W.eval v+j.eval v≤N.eval v) (space:N.eval v≤h.eval v):
    Works (N.eval v) (edge N W B a i j h) h v m (r.edge (W.eval v) (i.eval v) (j.eval v)):=by
  let dst:=next h;let l:=operand a;let target:=label W i j
  have x:(label W i j).eval v=W.eval v+(j.eval v-(i.eval v+1)):=rfl
  have q:target.eval v≤N.eval v:=by change (label W i j).eval v≤_;rw [x];omega
  have gt: (enabled a i j).Yields v m (N.eval v) (decide (i.eval v<j.eval v) && r.bin):=by
    have cmp:=lift_lt i j _ _ (fixed_yields true v m (N.eval v)) (fixed_yields false v m (N.eval v))
    have eq:(if i.eval v<j.eval v then true else false)=decide (i.eval v<j.eval v):=by split <;>simp_all
    rw [eq] at cmp
    apply binary_results _ _ _ cmp
    have p:=record_byte a v m r _ _ data_ (by omega : a.eval v+6≤N.eval v) 0 (by decide)
    exact bit_yields _ _ _ (by omega) (by simpa only [Nat.add_zero] using p.2)
  have head_:=ResidueVerdict.formula (N.eval v) (enabled a i j) h v m gt.1 space
  rw [gt.2] at head_
  have left_:=ResidueDeclared.result N target l B dst v m (by change a.eval v+6+B.eval v≤N.eval v;omega) q (by change N.eval v≤h.eval v+1;omega)
  have right_:=ResidueDeclared.result N target (l.plus B) B (next dst) v m fit q (by change N.eval v≤h.eval v+1+1;omega)
  change Works _ _ _ _ m (decide (ExplicitAddress.numeric m (a.eval v+6) (B.eval v)=target.eval v)) at left_
  change Works _ _ _ _ m (decide (ExplicitAddress.numeric m (a.eval v+6+B.eval v) (B.eval v)=target.eval v)) at right_
  rw [data_.left_] at left_;rw [data_.right_] at right_
  exact conjunction _ h v m space _ _ _ _ head_ (joined _ dst v m (by change N.eval v≤h.eval v+1;omega) _ _ _ _ _ left_ right_)

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.recognized_edge

