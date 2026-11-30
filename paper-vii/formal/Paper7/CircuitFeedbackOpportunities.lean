import Paper7.CircuitFeedbackPivotBits
import Paper7.CircuitFeedbackThreshold

namespace Paper7.CircuitBlocks.Feedback.Successor
open Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation CircuitLanguages.Relativized
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def roomBit (N K rank_ I:Term k):Formula k:=
  let j:=last k
  Formula.any (plus1 N) (whenLT j K.up (cell rank_.up (plus1 N.up) I.up j) (.fixed false))

theorem room_value (N K R I:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (f:ℕ→Bool)
    (index:I.eval v<N.eval v) (room:R.eval v+(N.eval v+1)*(N.eval v+1)≤dst)
    (data_:RankBoard m (R.eval v) (N.eval v) f):
    (roomBit N K R I).Yields v m dst (decide (CompactRank.count f (I.eval v)<K.eval v)):=by
  let n:=N.eval v;let q:=CompactRank.count f (I.eval v);let target:=K.eval v
  let want:=fun j:ℕ=>if j<target then decide (q=j) else false
  let term_:=whenLT (last k) K.up (cell R.up (plus1 N.up) I.up (last k)) (.fixed false)
  have draws:=any_results (plus1 N) term_ v m dst want (by
    intro j hj;let e:=CounterCode.Stmt.Emitter.extend v j
    have cell_:=at_cell R.up (plus1 N.up) I.up (last k) e m dst (R.eval v) (n+1) (n+1) (I.eval v) j
      (fun t z=>decide (CompactRank.count f t=z)) (Term.lifted ..) (congrArg (·+1) (Term.lifted ..)) (Term.lifted ..) (last_value ..)
      (by change I.eval v<N.eval v+1;omega) hj room data_
    have piece:=lift_lt (last k) K.up _ _ cell_ (fixed_yields false e m dst)
    simpa only [e,last_value,Term.lifted] using piece)
  have eq:(List.range (n+1)).any want=decide (q<target):=by
    apply Bool.eq_iff_iff.mpr;simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro ⟨j,_,hit⟩;unfold want at hit;split at hit
      · next lt=>rw [of_decide_eq_true hit];exact lt
      · contradiction
    · intro lt;refine ⟨q,?_,by simp [want,lt]⟩
      have le:=Ordinal.bound f (I.eval v);change q≤I.eval v at le;unfold n;omega
  change (roomBit N K R I).Yields v m dst (decide (q<target));rw [←eq];exact draws

def opportunity (N K flags rank_ I:Term k):Formula k:=binary (fun b r=>!b && r) (lineBit flags I) (roomBit N K rank_ I)
def opportunities (N K flags rank_ dest:Term k):Family k:=lineWrite N dest (opportunity N.up K.up flags.up rank_.up (last k))

theorem written (N K flags rank_ dest:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (xs:List Bool)
    (len:xs.length=N.eval v) (fit:flags.eval v+N.eval v≤dest.eval v) (room:rank_.eval v+(N.eval v+1)*(N.eval v+1)≤dest.eval v)
    (stored:Line m (flags.eval v) (N.eval v) (bit xs)) (book:RankBoard m (rank_.eval v) (N.eval v) (bit xs)):
    let out:=rows 0 m ((opportunities N K flags rank_ dest).rows v)
    Line out (dest.eval v) xs.length (viable (K.eval v) xs) ∧ agree (dest.eval v) out m:=by
  rw [len];apply line_result
  intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i
  have flag:=line_at flags.up (last k) e m (N.eval v) (dest.eval v) (bit xs) (by rwa [Term.lifted]) (by rwa [last_value]) (by rwa [Term.lifted])
  have room_:=room_value N.up K.up rank_.up (last k) e m (dest.eval v) (bit xs)
    (by simpa only [e,Term.lifted,last_value] using hi) (by simpa only [e,Term.lifted] using room) (by simpa only [e,Term.lifted] using book)
  rw [last_value] at flag room_;rw [Term.lifted] at room_
  exact binary_results _ _ _ flag room_

def fromBit (N sites B:Term k):Formula k:=Formula.any N
  (whenLE B.up (last k) (lineBit sites.up (last k)) (.fixed false))

theorem from_value (N V A:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst k_:ℕ) (xs:List Bool)
    (len:xs.length=N.eval v) (room:V.eval v+N.eval v≤dst) (bits:Line m (V.eval v) xs.length (viable k_ xs)):
    (fromBit N V A).Yields v m dst (from_ k_ xs (A.eval v)):=by
  let f:=fun i:ℕ=>decide (A.eval v ≤ i) && viable k_ xs i
  have result:=any_results N (whenLE A.up (last k) (lineBit V.up (last k)) (.fixed false)) v m dst f (by
    intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i
    have elem:=line_at V.up (last k) e m xs.length dst (viable k_ xs) (by rwa [Term.lifted,len]) (by rwa [last_value,len]) (by rwa [Term.lifted])
    have one:=lift_le A.up (last k) _ _ elem (fixed_yields false e m dst)
    simp only [e,Term.lifted,last_value] at one
    by_cases h:A.eval v ≤ i <;>simpa only [f,h,decide_true,decide_false,Bool.true_and,Bool.false_and,if_true,if_false] using one)
  rw [←len] at result;exact result

end Paper7.CircuitBlocks.Feedback.Successor
#print axioms Paper7.CircuitBlocks.Feedback.Successor.written
#print axioms Paper7.CircuitBlocks.Feedback.Successor.from_value

