import Paper7.NativeD2ReplyLoop
import Paper7.NativeCRTAllPrimes

namespace Paper7.NativeD2ReplySource
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def capT:Term 3:=(Term.constant 16).times (((Term.var 0).plus (.constant 2)).times ((Term.var 0).plus (.constant 2)))
def countT:Term 3:=capT.plus (.constant 1)
def wordT:Term 3:=(countT.times countT).plus (.constant 1)
def lenT:Term 3:=NativeD2Reply.lengthAt (.var 2) capT
def dataTop:Term 3:=countT.times (lenT.times (.var 1))
def endResidues:Term 3:=dataTop.plus (countT.times wordT)
def parameters (B n v:ℕ):Fin 3→ℕ:=![B,n,v]
def length (B v:ℕ):ℕ:=1+v*(NormalBarrier.Isolation.cap B-2)
def count (B:ℕ):ℕ:=NormalBarrier.Isolation.cap B+1
def flatten (L:ℕ) (c:ℕ→ℕ→ℕ) (i:ℕ):ℕ:=c (i/L) (i%L)
def payload (B n v:ℕ) (c:ℕ→ℕ→ℕ):List Bool:=
  NativeMoment.indexFile n (count B*length B v) (flatten (length B v) c)
@[irreducible] def routine:Family 3:=
  NativeD2Reply.family (.constant 0) (.var 1) lenT (.var 2) wordT dataTop endResidues countT

theorem cap_value (B n v:ℕ):capT.eval (parameters B n v)=NormalBarrier.Isolation.cap B:=by
  simp only [capT,Term.times_value,Term.plus,Term.eval,Bin.eval,parameters,
    Matrix.cons_val_zero,NormalBarrier.Isolation.cap,pow_two]
theorem count_value (B n v:ℕ):countT.eval (parameters B n v)=count B:=by
  change capT.eval (parameters B n v)+1=_;rw [cap_value];rfl
theorem word_value (B n v:ℕ):wordT.eval (parameters B n v)=NativeIntegerCRT.width B:=by
  change (countT.times countT).eval (parameters B n v)+1=_
  rw [Term.times_value,count_value,NativeIntegerCRT.width,pow_two];rfl
theorem length_value (B n v:ℕ):lenT.eval (parameters B n v)=length B v:=by
  change 1+((Term.var 2).times (capT.minus (.constant 2))).eval (parameters B n v)=_
  rw [Term.times_value]
  change 1+v*(capT.eval (parameters B n v)-2)=_
  rw [cap_value]
  rfl
theorem data_value (B n v:ℕ):dataTop.eval (parameters B n v)=count B*(length B v*n):=by
  rw [dataTop,Term.times_value,Term.times_value,count_value,length_value]
  rfl
theorem end_value (B n v:ℕ):endResidues.eval (parameters B n v)=
    count B*(length B v*n)+count B*NativeIntegerCRT.width B:=by
  change dataTop.eval (parameters B n v)+(countT.times wordT).eval (parameters B n v)=_
  rw [data_value,Term.times_value,count_value,word_value]

theorem payload_length (B n v:ℕ) (c:ℕ→ℕ→ℕ):
    (payload B n v c).length=count B*(length B v*n):=by
  rw [payload,NativeMoment.index_length];ring

theorem payload_word (B n v:ℕ) (c:ℕ→ℕ→ℕ) (q j:ℕ) (hq:q<count B) (hj:j<length B v):
    view (memory (payload B n v c)) (q*(length B v*n)+j*n) n=(BitStream.low n (c q j) []).reverse:=by
  have lp:0<length B v:=by unfold length;omega
  have index_:q*length B v+j<count B*length B v:=by
    have h:=Nat.mul_le_mul_right (length B v) hq
    rw [Nat.succ_mul] at h
    omega
  have h:=NativeMoment.blocks_field n (count B*length B v) 0 (q*length B v+j)
    (fun i=>(BitStream.low n (flatten (length B v) c i) []).reverse)
    (fun _=>by simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero])
    (memory (payload B n v c)) index_ (memory_view (payload B n v c))
  have flat:flatten (length B v) c (q*length B v+j)=c q j:=by
    have dv:(q*length B v+j)/length B v=q:=by
      rw [Nat.mul_comm q (length B v),Nat.mul_add_div lp,Nat.div_eq_of_lt hj,Nat.add_zero]
    have md:(q*length B v+j)%length B v=j:=by
      simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
    unfold flatten
    rw [dv,md]
  dsimp only at h
  rw [flat] at h
  convert h using 1
  ring

set_option maxHeartbeats 1200000 in
theorem computed (B n v:ℕ) (c:ℕ→ℕ→ℕ)
    (small:∀q<count B,q.Prime→ q≠2→ ∀j<NativeD2Reply.length v q,c q j<2^n):
    let env:=parameters B n v
    let out:=rows 0 (memory (payload B n v c)) (routine.rows env)
    (∀q<count B,q.Prime→ q≠2→ view out (dataTop.eval env+q*NativeIntegerCRT.width B)
      (NativeIntegerCRT.width B)=
      (BitStream.low (NativeIntegerCRT.width B) (NativeD2Reply.residue v q (c q)) []).reverse) ∧
      ∀j:ℕ,j<dataTop.eval env→ out j=memory (payload B n v c) j:=by
  let env:=parameters B n v
  have dv:dataTop.eval env=count B*(length B v*n):=data_value B n v
  have ev:endResidues.eval env=count B*(length B v*n)+count B*NativeIntegerCRT.width B:=end_value B n v
  have wv:wordT.eval env=NativeIntegerCRT.width B:=word_value B n v
  have lv:lenT.eval env=length B v:=length_value B n v
  have nv:(Term.var 1:Term 3).eval env=n:=rfl
  have vv:(Term.var 2:Term 3).eval env=v:=rfl
  have widths:∀q<count B,NativeD2Reply.length v q≤length B v:=by
    intro q hq
    unfold NativeD2Reply.length length
    have h:q≤NormalBarrier.Isolation.cap B:=by change q<NormalBarrier.Isolation.cap B+1 at hq;omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_left v (Nat.sub_le_sub_right h 2)) 1
  have all_:=NativeD2Reply.steps (.constant 0) (.var 1) lenT (.var 2) wordT dataTop endResidues env
    (memory (payload B n v c)) (count B) c (by rw [wv];unfold NativeIntegerCRT.width;omega)
    (by rw [nv,lv,dv];change 0+_≤_;omega)
    (by rw [wv,dv,ev])
    (by rw [vv,lv];exact widths)
    (by rw [vv,nv];exact small)
    (by
      intro q hq _ _ j hj
      rw [vv] at hj
      simp only [Term.eval,lv,Nat.zero_add]
      exact payload_word B n v c q j hq (hj.trans_le (widths q hq)))
    (count B) le_rfl
  rw [wv,vv] at all_
  simpa only [routine,NativeD2Reply.family,Family.rows,count_value,NativeD2Reply.sequence] using all_

end Paper7.NativeD2ReplySource
#print axioms Paper7.NativeD2ReplySource.computed
