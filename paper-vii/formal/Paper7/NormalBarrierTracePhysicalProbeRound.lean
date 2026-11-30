import Paper7.NormalBarrierTracePhysicalLoop
import Paper7.NormalBarrierBinaryModulusProbe

/-! At position i of the original input, return the trace of A·B^i and
physically multiply the live word by B for the next position. Each round
keeps every earlier output cell and the original modulus/basis words. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
def traceAddress (n r:Term k):=diagSlot n (r.plus n) n
def probeScratch (n r:Term k):=(traceAddress n r).plus (.constant 1)
def advanceAddress (n r:Term k):=resultAddress n (probeScratch n r)
def probeRound (n q b r:Term k):Family k:=
  .seq (traceCode n q r (r.plus n)) (clean n q r b (probeScratch n r))
def span_ (n:ℕ):=n+diagCost n*n+2+(n+n)*n
def spanTerm (n:Term k):=((n.plus ((diagSpace n).times n)).plus (.constant 2)).plus ((n.plus n).times n)
theorem span_value (n:Term k) (v:Fin k→ℕ):(spanTerm n).eval v=span_ (n.eval v):=by
  change n.eval v+((diagSpace n).times n).eval v+2+((n.plus n).times n).eval v=_
  rw [Term.times_value,Term.times_value,diag_space];rfl
theorem trace_position (n r:Term k) (v:Fin k→ℕ):
    (traceAddress n r).eval v=r.eval v+n.eval v+diagCost (n.eval v)*n.eval v:=slot_at ..
theorem next_position (n r:Term k) (v:Fin k→ℕ):
    (advanceAddress n r).eval v=r.eval v+span_ (n.eval v):=by
  change (traceAddress n r).eval v+1+(1+((n.plus n).times n).eval v)=_
  rw [trace_position,Term.times_value];change r.eval v+n.eval v+diagCost (n.eval v)*n.eval v+1+(1+(n.eval v+n.eval v)*n.eval v)=_
  unfold span_;omega

theorem probe_round (n q b r:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (modulus factor cur:Row (d+1))
    (N:n.eval v=d+1) (room:q.eval v+(d+1)≤r.eval v ∧ b.eval v+(d+1)≤r.eval v)
    (mod_:Encodes m (q.eval v) modulus) (B:Encodes m (b.eval v) factor) (current:Encodes m (r.eval v) cur):
    let z:=rows 0 m ((probeRound n q b r).rows v)
    agree (r.eval v) z m ∧ z ((traceAddress n r).eval v)=bit (Algebra.trace F (AdjoinRoot (divisor modulus)) (decode modulus cur)) ∧
      Encodes z ((advanceAddress n r).eval v) (multiply modulus cur factor).1:=by
  let mid:=rows 0 m ((traceCode n q r (r.plus n)).rows v);let base:=probeScratch n r
  have first:=trace_loop n q r (r.plus n) v m modulus cur N
    (by change q.eval v+(d+1)≤r.eval v+n.eval v ∧ r.eval v+(d+1)≤r.eval v+n.eval v;omega) mod_ current
  have bound:r.eval v+n.eval v≤base.eval v:=by
    change _≤(traceAddress n r).eval v+1;rw [trace_position];omega
  have M:Encodes mid (q.eval v) modulus:=fun i=>(first.1 _ (by change q.eval v+i.val<r.eval v+n.eval v;have h:=i.isLt;omega)).trans (mod_ i)
  have C:Encodes mid (r.eval v) cur:=fun i=>(first.1 _ (by change r.eval v+i.val<r.eval v+n.eval v;have h:=i.isLt;omega)).trans (current i)
  have F':Encodes mid (b.eval v) factor:=fun i=>(first.1 _ (by change b.eval v+i.val<r.eval v+n.eval v;have h:=i.isLt;omega)).trans (B i)
  have product:=clean_product n q r b base v mid modulus cur factor N
    (by exact ⟨room.1.trans (by omega),by omega,room.2.trans (by omega)⟩) M C F'
  simp only [probeRound,Family.rows,rows_append]
  refine ⟨fun i hi=>(product.1 _ (by omega)).trans (first.1 _ (by change i<r.eval v+n.eval v;omega)),?_,product.2⟩
  apply (product.1 _ (show (traceAddress n r).eval v<base.eval v from Nat.lt_succ_self _)).trans
  exact first.2

def stateWord (m a b:Row (d+1)):ℕ→Row (d+1)
  | 0=>a
  | j+1=>(multiply m (stateWord m a b j) b).1
theorem state_value (m a b:Row (d+1)) (j:ℕ):
    decode m (stateWord m a b j)=decode m a*(decode m b)^j:=by
  induction j with
  | zero=>simp only [stateWord,pow_zero,mul_one]
  | succ j ih=>rw [stateWord,(multiply_exact ..).1,ih,pow_succ,mul_assoc]

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.probe_round
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.state_value

