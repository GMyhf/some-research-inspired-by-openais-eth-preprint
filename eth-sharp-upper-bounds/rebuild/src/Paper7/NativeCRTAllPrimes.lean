import Paper7.NativeCRTPrimeLoop
import Paper7.NativeMomentSource

namespace Paper7.NativeCRTAllPrimes
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def capT:Term 1:=(Term.constant 16).times
  (((Term.var 0).plus (.constant 2)).times ((Term.var 0).plus (.constant 2)))
def countT:Term 1:=capT.plus (.constant 1)
def widthT:Term 1:=(countT.times countT).plus (.constant 1)
def stateAt:Term 1:=countT.times widthT
def params (B:ℕ):Fin 1→ℕ:=fun _=>B
@[irreducible] def family:Family 1:=.seq (NativeCRTInitialState.family stateAt widthT)
  (NativeCRTPrimeLoop.family stateAt widthT (.constant 0) countT)
def payload (B:ℕ) (r:ℕ→ℕ):List Bool:=
  NativeMoment.indexFile (NativeIntegerCRT.width B) (NormalBarrier.Isolation.cap B+1) r

theorem cap_value (B:ℕ):capT.eval (params B)=NormalBarrier.Isolation.cap B:=by
  simp only [capT,Term.times_value,Term.plus,Term.eval,Bin.eval,params,NormalBarrier.Isolation.cap,pow_two]
theorem count_value (B:ℕ):countT.eval (params B)=NormalBarrier.Isolation.cap B+1:=by
  change capT.eval (params B)+1=_
  rw [cap_value]
theorem width_value (B:ℕ):widthT.eval (params B)=NativeIntegerCRT.width B:=by
  change (countT.times countT).eval (params B)+1=_
  rw [Term.times_value,count_value,NativeIntegerCRT.width,pow_two]
theorem state_value (B:ℕ):stateAt.eval (params B)=(NormalBarrier.Isolation.cap B+1)*NativeIntegerCRT.width B:=by
  rw [stateAt,Term.times_value,count_value,width_value]

theorem payload_length (B:ℕ) (r:ℕ→ℕ):
    (payload B r).length=(NormalBarrier.Isolation.cap B+1)*NativeIntegerCRT.width B:=NativeMoment.index_length ..

theorem payload_word (B:ℕ) (r:ℕ→ℕ) (q:ℕ) (hq:q<NormalBarrier.Isolation.cap B+1):
    view (memory (payload B r)) (q*NativeIntegerCRT.width B) (NativeIntegerCRT.width B)=
      NativeCRTMergeFile.padded (NativeIntegerCRT.width B) (r q):=by
  have h:=NativeMoment.blocks_field (NativeIntegerCRT.width B) (NormalBarrier.Isolation.cap B+1) 0 q
    (fun i=>NativeCRTMergeFile.padded (NativeIntegerCRT.width B) (r i))
    (fun _=>by simp only [NativeCRTMergeFile.padded,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero])
    (memory (payload B r)) hq (memory_view (payload B r))
  simpa only [Nat.zero_add,Nat.mul_comm] using h

set_option maxHeartbeats 1200000 in
theorem computed (B:ℕ) (r:ℕ→ℕ)
    (answers:∀q<NormalBarrier.Isolation.cap B+1,q.Prime→ q≠2→ r q<q):
    let v:=params B
    let out:=rows 0 (memory (payload B r)) (family.rows v)
    view out (stateAt.eval v) (2*NativeIntegerCRT.width B)=NativeCRTMergeFile.file (NativeIntegerCRT.width B)
      (NativeCRTIteration.state r (NormalBarrier.Isolation.cap B+1)).1
      (NativeCRTIteration.state r (NormalBarrier.Isolation.cap B+1)).2 ∧
      ∀j:ℕ,j<stateAt.eval v→ out j=memory (payload B r) j:=by
  let v:=params B
  let mem:=memory (payload B r)
  let mid:=rows 0 mem ((NativeCRTInitialState.family stateAt widthT).rows v)
  have wv:widthT.eval v=NativeIntegerCRT.width B:=width_value B
  have av:stateAt.eval v=(NormalBarrier.Isolation.cap B+1)*NativeIntegerCRT.width B:=state_value B
  have wp:0<widthT.eval v:=by rw [wv];unfold NativeIntegerCRT.width;omega
  have initial:=NativeCRTInitialState.computed stateAt widthT v mem wp
  have loop:=NativeCRTPrimeLoop.steps stateAt widthT (.constant 0) v mid r
    (NormalBarrier.Isolation.cap B+1) wp (by rw [wv,av];change 0+_≤_;omega) answers
    (by
      intro q hq _ _
      have fit:q*NativeIntegerCRT.width B+NativeIntegerCRT.width B≤stateAt.eval v:=by
        rw [av]
        have h:=Nat.mul_le_mul_right (NativeIntegerCRT.width B) hq
        simpa only [Nat.succ_mul] using h
      have h:=(below_view mem mid (stateAt.eval v) _ _ initial.2 fit).trans (payload_word B r q hq)
      simpa only [wv,Term.eval,Nat.zero_add] using h)
    (by intro i hi;rw [wv];exact NativeCRTIteration.word_bound B i r hi)
    initial.1 (NormalBarrier.Isolation.cap B+1) le_rfl
  dsimp only
  rw [family,Family.rows,rows_append]
  constructor
  · simpa only [NativeCRTPrimeLoop.family,Family.rows,count_value,wv,NativeCRTPrimeLoop.sequence] using loop.1
  · intro j hj
    have keep:=(loop.2 j hj).trans (initial.2 j hj)
    simpa only [NativeCRTPrimeLoop.family,Family.rows,count_value,NativeCRTPrimeLoop.sequence] using keep

end Paper7.NativeCRTAllPrimes
#print axioms Paper7.NativeCRTAllPrimes.computed
