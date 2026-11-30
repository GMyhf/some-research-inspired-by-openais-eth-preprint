import Paper7.NativeD2ReplySource
import Paper7.NativeCRTIntegerFile

namespace Paper7.NativeD2ReplyInteger
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  NativeD2ReplySource

def centerWork:Term 3:=(endResidues.plus wordT).plus wordT
def resultT:Term 3:=NativeCenteredBytes.resultAt centerWork wordT
@[irreducible] def routine:Family 3:=.seq NativeD2ReplySource.routine
  (.seq (NativeCRTInitialState.family endResidues wordT)
    (.seq (NativeCRTPrimeLoop.family endResidues wordT dataTop countT)
      (NativeCenteredBytes.family centerWork wordT endResidues (endResidues.plus wordT))))

set_option maxHeartbeats 1600000 in
theorem computed (B n v:ℕ) (c:ℕ→ℕ→ℕ) (z:ℤ) (bound:z.natAbs≤2^B)
    (small:∀q<count B,q.Prime→ q≠2→ ∀j<NativeD2Reply.length v q,c q j<2^n)
    (answers:∀q<count B,q.Prime→ q≠2→ NativeD2Reply.residue v q (c q)=(z:ZMod q).val):
    view (rows 0 (memory (payload B n v c)) (routine.rows (parameters B n v)))
      (resultT.eval (parameters B n v)) (NativeIntegerCRT.width B+1)=NativeCRTIntegerFile.file B z:=by
  let env:=parameters B n v
  let m:=memory (payload B n v c)
  let r:=fun q=>NativeD2Reply.residue v q (c q)
  let N:=count B
  let W:=NativeIntegerCRT.width B
  let a:=endResidues.eval env
  let m1:=rows 0 m (NativeD2ReplySource.routine.rows env)
  let m2:=rows 0 m1 ((NativeCRTInitialState.family endResidues wordT).rows env)
  let m3:=rows 0 m2 ((NativeCRTPrimeLoop.family endResidues wordT dataTop countT).rows env)
  have wv:wordT.eval env=W:=word_value B n v
  have cv:countT.eval env=N:=count_value B n v
  have av:a=dataTop.eval env+N*W:=by
    change (dataTop.plus (countT.times wordT)).eval env=_
    change dataTop.eval env+(countT.times wordT).eval env=_
    rw [Term.times_value,cv,wv]
  have wp:0<wordT.eval env:=by rw [wv];unfold W NativeIntegerCRT.width;omega
  have table:=NativeD2ReplySource.computed B n v c small
  have initial:=NativeCRTInitialState.computed endResidues wordT env m1 wp
  have rq:∀q<N,q.Prime→ q≠2→ r q<q:=by
    intro q hq qp _
    change NativePrimeHorner.polynomial _ _ _%q<q
    exact Nat.mod_lt _ qp.pos
  have words:∀q<N,q.Prime→ q≠2→ view m2 (dataTop.eval env+q*wordT.eval env) (wordT.eval env)=
      NativeCRTMergeFile.padded (wordT.eval env) (r q):=by
    intro q hq qp qo
    have h:=Nat.mul_le_mul_right W hq
    rw [Nat.succ_mul] at h
    rw [wv]
    exact (below_view m1 m2 a _ _ initial.2 (by omega)).trans (table.1 q hq qp qo)
  have loop:=NativeCRTPrimeLoop.steps endResidues wordT dataTop env m2 r N wp
    (by rw [wv];exact av.ge) rq words
    (by intro i hi;rw [wv];exact NativeCRTIteration.word_bound B i r hi)
    initial.1 N le_rfl
  have stateword:view m3 a (2*W)=NativeCRTMergeFile.file W (NativeCRTIteration.state r N).1 (NativeCRTIteration.state r N).2:=by
    simpa only [m3,a,NativeCRTPrimeLoop.family,Family.rows,cv,wv,NativeCRTPrimeLoop.sequence] using loop.1
  let M:=(NativeCRTIteration.state r N).1
  let X:=(NativeCRTIteration.state r N).2
  have parts:=NativeCRTInitialState.parts m3 a W M X stateword
  have xm:X<M:=(NativeCRTIteration.complete r N rq).1
  have room:M<2^(wordT.eval env):=by rw [wv];exact NativeCRTIteration.word_bound B N r le_rfl
  have work_:centerWork.eval env=a+wordT.eval env+wordT.eval env:=rfl
  have final_:=NativeCenteredBytes.computed centerWork wordT endResidues (endResidues.plus wordT)
    env m3 M X xm room (by omega)
    (by change a+wordT.eval env+wordT.eval env≤_;exact work_.symm.le)
    (by rw [wv];exact parts.1)
    (by change view m3 (a+wordT.eval env) (wordT.eval env)=_;rw [wv];exact parts.2)
  have exact_:NativeIntegerCRT.centered M X=z:=NativeCRTIteration.exact_integer B z r bound answers
  have target:NativeCenteredBytes.file W M X=NativeCRTIntegerFile.file B z:=by
    rw [NativeCenteredBytes.canonical_file _ M X xm,exact_]
    rfl
  rw [wv,target] at final_
  rw [routine,Family.rows,rows_append,Family.rows,rows_append,Family.rows,rows_append]
  exact final_.1

end Paper7.NativeD2ReplyInteger
#print axioms Paper7.NativeD2ReplyInteger.computed
