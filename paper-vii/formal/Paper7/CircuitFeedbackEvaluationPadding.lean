import Paper7.CircuitFeedbackEvaluationCount
import Paper7.CircuitBlocksLocalIncrement

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation CircuitLanguages.Relativized Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def beyond (N R J:Term k):Formula k:=Formula.any (plus1 J) (cell R.up (plus1 N.up) N.up (last k))
theorem beyond_value (N R J:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (f:ℕ→Bool)
    (small:J.eval v≤N.eval v) (room:R.eval v+(N.eval v+1)*(N.eval v+1)≤dst) (data_:RankBoard m (R.eval v) (N.eval v) f):
    (beyond N R J).Yields v m dst (decide (CompactRank.count f (N.eval v)≤J.eval v)):=by
  let a:=CompactRank.count f (N.eval v)
  have res:=any_results (plus1 J) (cell R.up (plus1 N.up) N.up (last k)) v m dst (fun q=>decide (a=q)) (by
    intro q hq;let e:=CounterCode.Stmt.Emitter.extend v q;change q<J.eval v+1 at hq
    exact at_cell R.up (plus1 N.up) N.up (last k) e m dst _ _ _ _ _ (fun i j=>decide (CompactRank.count f i=j))
      (Term.lifted ..) (congrArg (·+1) (Term.lifted N v q)) (Term.lifted ..) (last_value ..) (Nat.lt_succ_self _) (by change q<N.eval v+1;omega) room data_)
  have eq:((List.range (J.eval v+1)).any (fun q=>decide (a=q)))=decide (a≤J.eval v):=by
    apply Bool.eq_iff_iff.mpr;simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
    exact ⟨fun ⟨q,h,eq⟩=>by omega,fun h=>⟨a,by omega,rfl⟩⟩
  rw [←eq];exact res

def padding (H N R V:Term k):Formula k:=binary (fun z _=>!z)
  (Formula.any H (binary (· && ·) (beyond N.up R.up (last k)) (lineBit V.up (last k)))) (.fixed false)
theorem padded (H N R V:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst a:ℕ) (f:ℕ→Bool) (bound:a<2^H.eval v)
    (hn:H.eval v≤N.eval v) (room:R.eval v+(N.eval v+1)*(N.eval v+1)≤dst) (vs:V.eval v+H.eval v≤dst)
    (data_:RankBoard m (R.eval v) (N.eval v) f) (word:Number m (V.eval v) (H.eval v) a):
    (padding H N R V).Yields v m dst (decide (a<2^CompactRank.count f (N.eval v))):=by
  let d:=CompactRank.count f (N.eval v);let bad:=fun i=>decide (d ≤ i) && a.testBit i
  let check_:=binary (· && ·) (beyond N.up R.up (last k)) (lineBit V.up (last k))
  have read_:=any_results H check_ v m dst bad (by
    intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i
    have left_:=beyond_value N.up R.up (last k) e m dst f (by rw [last_value,Term.lifted];omega) (by simpa only [e,Term.lifted] using room) (by simpa only [e,Term.lifted] using data_)
    have val_:(lineBit V.up (last k)).Yields e m dst (a.testBit i):=by
      apply bit_yields
      · change V.up.eval e+(last k).eval e<dst;rw [Term.lifted,last_value];omega
      · change m (V.up.eval e+(last k).eval e:ℕ)=_;rw [Term.lifted,last_value];exact word ⟨i,hi⟩
    simpa only [bad,check_,d,e,Term.lifted,last_value] using binary_results (· && ·) _ _ left_ val_)
  have result:=binary_results (fun y _=>!y) _ _ read_ (fixed_yields false v m dst)
  have eq:(!(List.range (H.eval v)).any bad)=decide (a<2^d):=by
    apply Bool.eq_iff_iff.mpr;simp only [Bool.not_eq_true',List.any_eq_false,List.mem_range,bad,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro all_;apply Nat.lt_pow_two_of_testBit;intro i high
      by_cases low:i<H.eval v
      · exact Bool.eq_false_iff.mpr (fun on_=>all_ i low ⟨high,on_⟩)
      · exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt low)))
    · intro low i _ ok;have range_:a<2^i:=low.trans_le (Nat.pow_le_pow_right (by decide) ok.1)
      exact (Nat.not_le_of_gt range_) (Nat.ge_two_pow_of_testBit ok.2)
  rw [←eq];exact result

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.padded

