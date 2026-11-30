import Paper7.NormalBarrierTracePhysicalProbeRound

/-! Generate all w original assignment coordinates from the chosen
binary modulus, the two original field words and the public width. The
register loop holds A·B^i before coordinate i, and each previously
computed absolute-trace bit survives subsequent arithmetic. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
def record (n start j:Term k):=start.plus ((spanTerm n).times j)
def rounds (n q b start width:Term k):Family k:=
  .each width (probeRound n.up q.up b.up (record n.up start.up index))
def bitAt (modulus a b:Row (d+1)) (j:ℕ):Bool:=bit (Algebra.trace F (AdjoinRoot (divisor modulus)) (decode modulus a*(decode modulus b)^j))
def offset (n:ℕ):=n+diagCost n*n
theorem offset_lt (n:ℕ):offset n<span_ n:=by dsimp only [offset,span_];omega
theorem record_value (n start j:Term k) (v:Fin k→ℕ):
    (record n start j).eval v=start.eval v+span_ (n.eval v)*j.eval v:=by
  change start.eval v+((spanTerm n).times j).eval v=_
  rw [Term.times_value,span_value]

theorem point_loop (n q b start width:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (modulus a f:Row (d+1))
    (N:n.eval v=d+1) (room:q.eval v+(d+1)≤start.eval v ∧ b.eval v+(d+1)≤start.eval v)
    (mod_:Encodes m (q.eval v) modulus) (A:Encodes m (start.eval v) a) (B:Encodes m (b.eval v) f):
    let out:=rows 0 m ((rounds n q b start width).rows v)
    agree (start.eval v) out m ∧ ∀j<width.eval v,
      out (start.eval v+span_ (d+1)*j+offset (d+1):ℕ)=bitAt modulus a f j:=by
  let u0:=start.eval v;let s:=span_ (d+1);let o:=offset (d+1)
  let at_:=fun j=>u0+s*j
  let body:=probeRound n.up q.up b.up (record n.up start.up index)
  let P:=fun j (z:ℤ→Bool)=>agree u0 z m ∧ Encodes z (at_ j) (stateWord modulus a f j) ∧
    ∀i<j,z (at_ i+o:ℕ)=bitAt modulus a f i
  have base:P 0 m:=⟨fun _ _=>rfl,by simpa only [at_,Nat.mul_zero,Nat.add_zero,stateWord,u0] using A,by simp⟩
  have step_ (j:ℕ) (_:j<width.eval v) (z:ℤ→Bool) (prior:P j z):P (j+1) (rows 0 z (body.rows (extend v j))):=by
    let u:=extend v j;let r:=record n.up start.up index
    have nn:n.up.eval u=d+1:=(Term.lifted ..).trans N
    have adr:r.eval u=at_ j:=by rw [record_value,nn];change start.up.eval (extend v j)+s*index.eval (extend v j)=_;rw [Term.lifted,index_value]
    have qa:q.up.eval u=q.eval v:=Term.lifted ..;have ba:b.up.eval u=b.eval v:=Term.lifted ..
    have enough:u0≤at_ j:=Nat.le_add_right ..
    have co:Encodes z (q.up.eval u) modulus:=by rw [qa];exact fun i=>(prior.1 _ (by have h:=i.isLt;omega)).trans (mod_ i)
    have fa:Encodes z (b.up.eval u) f:=by rw [ba];exact fun i=>(prior.1 _ (by have h:=i.isLt;omega)).trans (B i)
    have done_:=probe_round n.up q.up b.up r u z modulus f (stateWord modulus a f j) nn
      (by rw [qa,ba,adr];exact ⟨room.1.trans enough,room.2.trans enough⟩) co fa (adr.symm ▸ prior.2.1)
    have next_:(advanceAddress n.up r).eval u=at_ (j+1):=by
      rw [next_position,nn,adr];simp [at_,s,Nat.mul_succ,Nat.add_assoc]
    have digit:(traceAddress n.up r).eval u=at_ j+o:=by
      rw [trace_position,nn,adr];dsimp only [o,offset];omega
    refine ⟨fun i hi=>(done_.1 _ (adr.symm ▸ hi.trans_le enough)).trans (prior.1 _ hi),next_ ▸ done_.2.2,?_⟩
    intro i hi
    by_cases eq:i=j
    · subst i;rw [←digit];exact done_.2.1.trans (congrArg bit (congrArg (Algebra.trace F (AdjoinRoot (divisor modulus))) (state_value modulus a f j)))
    · have lt:i<j:=by omega
      have room_:at_ i+o<at_ j:=by
        have h:s*(i+1)≤s*j:=Nat.mul_le_mul_left s lt
        have off:o<s:=offset_lt _
        dsimp only [at_];rw [Nat.mul_succ] at h;omega
      exact (done_.1 _ (adr.symm ▸ room_)).trans (prior.2.2 i lt)
  have run_:=NativeGraphCounter.folded body width v m P base step_
  exact ⟨run_.1,run_.2.2⟩

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.point_loop

