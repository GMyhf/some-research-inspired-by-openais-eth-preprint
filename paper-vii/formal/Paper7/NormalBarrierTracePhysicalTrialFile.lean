import Paper7.NormalBarrierTracePhysicalRemainder
import Paper7.NativeDfsRawFiles
import Paper7.NativeBinaryPrefixMemory

/-! A single fixed ordinary machine reads two coefficient words from its
original file and emits the true divisibility bit. Its time and all-time
space are polynomial in the two dynamic degrees. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Trial
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots.Stream NativeBinary PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
attribute [local instance] Classical.propDecidable

structure Job where
  d:ℕ
  w:ℕ
  modulus:Row (d+1)
  numerator:Row w
def v (j:Job):Fin 2→ℕ:=![j.d+1,j.w]
def data_ (j:Job):=RawTape.bits j.modulus++RawTape.bits j.numerator
def source (j:Job):=rawSource (by decide:2≤252) (v j) (data_ j)
def answer (j:Job):=[dividesWord j.modulus j.numerator]
def n:Term 2:=.var 0
def w:Term 2:=.var 1
def base:Term 2:=n.plus w
def out:Term 2:=slot base n w
def end_:Term 2:=out.plus n
def code:Family 2:=division n (.constant 0) n w base

theorem bits_at (r:Row h) (i:Fin h):memory (RawTape.bits r) i.val=bit (entry r i):=by
  have z:=(memory_at (RawTape.bits r) ⟨i.val,by rw [RawTape.bits_length];exact i.isLt⟩)
  simpa only [RawTape.bits,List.get_eq_getElem,List.getElem_ofFn] using z

theorem room (j:Job):out.eval (v j)=(j.d+1+j.w)+(j.d+1)*j.w:=by
  change base.eval (v j)+(n.times w).eval (v j)=_;rw [Term.times_value];rfl
theorem printed:Prints source answer:=by
  obtain ⟨D,o,H,A,e,run_,report⟩:=physical (by decide:2≤252) code (put (noBits n out)) (.constant 1) end_
  apply (copy source).raw run_
  intro j
  let μ:=memory (data_ j);let z:=rows 0 μ (code.rows (v j))
  have mod_:Encodes μ 0 j.modulus:=by
    intro i;change memory (RawTape.bits j.modulus++RawTape.bits j.numerator) (0+i.val:ℕ)=_
    rw [Nat.zero_add,prefix_memory];exact bits_at j.modulus i
    rw [RawTape.bits_length];exact i.isLt
  have num:Encodes μ (j.d+1) j.numerator:=by
    intro i;have offset:=suffix_memory (RawTape.bits j.modulus) (RawTape.bits j.numerator) i.val
    rw [RawTape.bits_length] at offset;exact offset.trans (bits_at j.numerator i)
  have d_:n.eval (v j)=j.d+1:=rfl;have k_:w.eval (v j)=j.w:=rfl
  have t:base.eval (v j)=j.d+1+j.w:=rfl
  have result:=remainder_word n (.constant 0) n w base (v j) μ j.modulus j.numerator d_ k_
    (by rw [t];change 0+(j.d+1)≤_;omega) (by rw [d_,t]) mod_ num
  have eq:Encodes z (out.eval (v j)) (remainder j.modulus j.numerator).1:=by
    simpa only [room,t] using result.2
  have top:out.eval (v j)+(j.d+1)≤end_.eval (v j):=le_rfl
  have test:=noBits_exact n out (v j) z _ (end_.eval (v j)) d_ top eq
  have report_:=report (v j) (data_ j) (show 0<1 by decide)
  rw [one_] at report_
  apply report_.trans;apply congrArg List.singleton;apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq];exact test

theorem exact (j:Job):answer j=[true] ↔ divisor j.modulus ∣ divisor j.numerator:=by
  simp only [answer,List.cons.injEq,and_true];exact dividesWord_exact .. 

end Paper7.NormalBarrier.BinaryModulus.Physical.Trial
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Trial.printed
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Trial.exact

