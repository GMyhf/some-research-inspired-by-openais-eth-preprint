import Paper7.NormalBarrierTracePhysicalRound

/-! The full absolute trace computes all actual basis-product diagonal
coordinates, accumulates them in characteristic two, and leaves the trace
in an explicit measured RAM cell. No preloaded basis or trace is read. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
def diagSlot (n base j:Term k):=base.plus ((diagSpace n).times j)
def traceRows (n q a base:Term k):Family k:=
  .each n (traceRound n.up q.up a.up index (diagSlot n.up base.up index))
def traceCode (n q a base:Term k):Family k:=
  .seq (gateTemplate base base base (fun _ _=>false)) (traceRows n q a base)
theorem slot_at (n base j:Term k) (v:Fin k→ℕ):
    (diagSlot n base j).eval v=base.eval v+diagCost (n.eval v)*j.eval v:=by
  change base.eval v+((diagSpace n).times j).eval v=_
  rw [Term.times_value,diag_space]

theorem trace_loop (n q a base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (modulus x:Row (d+1))
    (N:n.eval v=d+1) (room:q.eval v+(d+1)≤base.eval v ∧ a.eval v+(d+1)≤base.eval v)
    (mod_:Encodes m (q.eval v) modulus) (given:Encodes m (a.eval v) x):
    let end_:=rows 0 m ((traceCode n q a base).rows v)
    agree (base.eval v) end_ m ∧ end_ ((diagSlot n base n).eval v)=bit (Algebra.trace F (AdjoinRoot (divisor modulus)) (decode modulus x)):=by
  let body:=traceRound n.up q.up a.up index (diagSlot n.up base.up index)
  let init:=rows 0 m ((gateTemplate base base base (fun _ _=>false)).rows v)
  let s:=fun j=>base.eval v+diagCost (d+1)*j
  let P:=fun j (z:ℤ→Bool)=>agree (base.eval v) z m ∧ z (s j)=bit (partialTrace modulus x j)
  have zero:P 0 init:=by
    refine ⟨fun i hi=>?_,?_⟩
    · unfold init;rw [LowWeight.Physical.oneGate,if_neg (Nat.ne_of_lt hi)]
    · change init (base.eval v+diagCost (d+1)*0:ℕ)=_;rw [Nat.mul_zero,Nat.add_zero]
      unfold init;rw [LowWeight.Physical.oneGate,if_pos rfl];simp [partialTrace,bit]
  have step_ (j:ℕ) (small:j<n.eval v) (z:ℤ→Bool) (old:P j z):P (j+1) (rows 0 z (body.rows (extend v j))):=by
    let u:=extend v j;let i:Fin (d+1):=⟨j,N ▸ small⟩;let acc:=diagSlot n.up base.up index
    have nn:n.up.eval u=d+1:=(Term.lifted ..).trans N
    have at_:acc.eval u=s j:=by rw [slot_at,nn];change base.up.eval (extend v j)+diagCost (d+1)*index.eval (extend v j)=_;rw [Term.lifted,index_value]
    have next_:(diagNext n.up acc).eval u=s (j+1):=by
      change acc.eval u+(diagSpace n.up).eval u=_
      rw [at_,diag_space,nn];simp [s,Nat.mul_succ,Nat.add_assoc]
    have above:base.eval v≤s j:=Nat.le_add_right ..
    have q_:q.up.eval u=q.eval v:=Term.lifted ..;have a_:a.up.eval u=a.eval v:=Term.lifted ..
    have M:Encodes z (q.up.eval u) modulus:=by rw [q_];exact fun i=>(old.1 _ (by have h:=i.isLt;omega)).trans (mod_ i)
    have X:Encodes z (a.up.eval u) x:=by rw [a_];exact fun i=>(old.1 _ (by have h:=i.isLt;omega)).trans (given i)
    have taken:=trace_round n.up q.up a.up index acc u z modulus x i (partialTrace modulus x j) nn (index_value ..)
      (by rw [q_,a_,at_];exact ⟨room.1.trans above,room.2.trans above⟩) M X (at_.symm ▸ old.2)
    refine ⟨fun t ht=>(taken.1 _ (at_.symm ▸ ht.trans_le above)).trans (old.1 _ ht),?_⟩
    change rows 0 z (body.rows u) (s (j+1))=bit (partialTrace modulus x (j+1))
    rw [←next_,partialTrace,Finset.sum_range_succ];exact taken.2
  have done_:=NativeGraphCounter.folded body n v init P zero step_
  simp only [traceCode,Family.rows,rows_append]
  refine ⟨done_.1,?_⟩
  rw [slot_at,N,←full_trace]
  have bound:=done_.2
  change rows 0 init ((Family.each n body).rows v) (s (n.eval v))=bit (partialTrace modulus x (n.eval v)) at bound
  rw [N] at bound;exact bound

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.trace_loop

