import Paper7.NormalBarrierTracePhysicalDiagonal
import Paper7.NormalBarrierLowWeightRound

/-! One true word multiplication and a single XOR sample one diagonal
entry of the multiplication matrix. The previous accumulator and the
entire input prefix remain readable in their physical cells. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
def diagSpace (n:Term k):=(((n.plus n).times n).plus (n.plus n)).plus (.constant 2)
def diagCost (k:ℕ):=(k+k)*k+(k+k)+2
def diagStart (acc:Term k):=acc.plus (.constant 1)
def diagNext (n acc:Term k):=acc.plus (diagSpace n)
def diagDigit (n acc i:Term k):=(diagonalAddress n (diagStart acc)).plus i
def traceRound (n q a i acc:Term k):Family k:=
  .seq (diagonalWord n q a i (diagStart acc)) (gateTemplate acc (diagDigit n acc i) (diagNext n acc) Bool.xor)

theorem diag_space (n:Term k) (v:Fin k→ℕ):(diagSpace n).eval v=diagCost (n.eval v):=by
  change ((n.plus n).times n).eval v+(n.eval v+n.eval v)+2=_;rw [Term.times_value];rfl

theorem trace_round (n q a i acc:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (modulus x:Row (d+1)) (j:Fin (d+1)) (u:F) (N:n.eval v=d+1) (I:i.eval v=j.val)
    (room:q.eval v+(d+1)≤acc.eval v ∧ a.eval v+(d+1)≤acc.eval v)
    (mod_:Encodes m (q.eval v) modulus) (given:Encodes m (a.eval v) x) (flag:m (acc.eval v)=bit u):
    let z:=rows 0 m ((traceRound n q a i acc).rows v)
    agree (acc.eval v) z m ∧ z ((diagNext n acc).eval v)=bit (u+diagonal modulus x j.val):=by
  let tr:=diagonalWord n q a i (diagStart acc);let z:=rows 0 m (tr.rows v)
  have first:=diagonal_word n q a i (diagStart acc) v m modulus x j N I
    (by change q.eval v+(d+1)≤acc.eval v+1 ∧ a.eval v+(d+1)≤acc.eval v+1;omega) mod_ given
  have byte:z (acc.eval v)=bit u:=(first.1 _ (Nat.lt_succ_self _)).trans flag
  have cell:z ((diagDigit n acc i).eval v)=bit (diagonal modulus x j.val):=by
    change z ((diagonalAddress n (diagStart acc)).eval v+i.eval v:ℕ)=_
    rw [I,diagonal,dif_pos j.isLt];exact first.2 j
  have next_:(diagNext n acc).eval v=acc.eval v+diagCost (d+1):=by
    change acc.eval v+(diagSpace n).eval v=_;rw [diag_space,N]
  have ne:acc.eval v≤(diagNext n acc).eval v:=by rw [next_];exact Nat.le_add_right ..
  simp only [traceRound,Family.rows,rows_append]
  refine ⟨fun p hp=>?_,?_⟩
  · change rows 0 z ((gateTemplate acc (diagDigit n acc i) (diagNext n acc) Bool.xor).rows v) p=m p
    rw [LowWeight.Physical.oneGate,if_neg (Nat.ne_of_lt (hp.trans_le ne))]
    exact first.1 _ (hp.trans_le (Nat.le_succ _))
  · change rows 0 z ((gateTemplate acc (diagDigit n acc i) (diagNext n acc) Bool.xor).rows v) ((diagNext n acc).eval v)=_
    rw [LowWeight.Physical.oneGate,if_pos rfl,byte,cell,bit_add]

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.trace_round

