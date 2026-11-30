import Paper7.NormalBarrierTracePhysicalPointLoop
import Paper7.NormalBarrierTracePhysicalTrialFile

/-! One original file contains the public field degree and circuit width,
followed by the actual modulus, B, and A. The fixed ordinary machine
prints the complete vector of true absolute traces without supplied
multiplication data, a basis table or an evaluation oracle. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Probe
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots.Stream NativeBinary PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
attribute [local instance] Classical.propDecidable

structure Job where
  d:ℕ
  w:ℕ
  modulus:Row (d+1)
  parameter:Row (d+1)
  argument:Row (d+1)
def v (j:Job):Fin 2→ℕ:=![j.d+1,j.w]
def payload (j:Job):=RawTape.bits j.modulus++(RawTape.bits j.parameter++RawTape.bits j.argument)
def source (j:Job):=rawSource (by decide:2≤252) (v j) (payload j)
def answer (j:Job):=List.ofFn (fun i:Fin j.w=>bitAt j.modulus j.argument j.parameter i.val)
def n:Term 2:=.var 0
def w:Term 2:=.var 1
def origin:Term 2:=n.plus n
def dest:Term 2:=record n origin w
def slot_ :Term 3:=traceAddress n.up (record n.up origin.up index)
def gather:Family 2:=NativeGraphCounter.fill w dest dest (.read slot_)
def code:Family 2:=.seq (rounds n (.constant 0) n origin w) gather

theorem layout (j:Job):
    let μ:=memory (payload j);let k:=j.d+1
    Encodes μ 0 j.modulus ∧ Encodes μ k j.parameter ∧ Encodes μ (k+k) j.argument:=by
  let ms:=RawTape.bits j.modulus;let bs:=RawTape.bits j.parameter;let as_:=RawTape.bits j.argument
  let k:=j.d+1
  have M:ms.length=k:=RawTape.bits_length ..;have B:bs.length=k:=RawTape.bits_length ..
  constructor
  · intro i;change memory (ms++(bs++as_)) (0+i.val:ℕ)=_
    rw [Nat.zero_add,prefix_memory _ _ _ (M.symm ▸ i.isLt)];exact Trial.bits_at .. 
  constructor
  · intro i;change memory (ms++(bs++as_)) (k+i.val:ℕ)=_
    have h:=suffix_memory ms (bs++as_) i.val;rw [M] at h;rw [h,prefix_memory _ _ _ (B.symm ▸ i.isLt)]
    exact Trial.bits_at ..
  · intro i;change memory (ms++(bs++as_)) (k+k+i.val:ℕ)=_
    have h:=suffix_memory ms (bs++as_) (k+i.val);rw [M] at h
    have a:=suffix_memory bs as_ i.val;rw [B] at a
    rw [Nat.add_assoc,h,a];exact Trial.bits_at ..

theorem output (j:Job):view (rows 0 (memory (payload j)) (code.rows (v j))) (dest.eval (v j)) (w.eval (v j))=answer j:=by
  let k:=j.d+1;let t:=v j;let μ:=memory (payload j);let z:=rows 0 μ ((rounds n (.constant 0) n origin w).rows t)
  have N:n.eval t=k:=rfl;have W:w.eval t=j.w:=rfl;have O:origin.eval t=k+k:=rfl
  have init:=layout j
  have got:=point_loop n (.constant 0) n origin w t μ j.modulus j.argument j.parameter N (by change 0+k≤k+k ∧ k+k≤k+k;omega)
    init.1 init.2.2 init.2.1
  have end_:dest.eval t=(k+k)+span_ k*j.w:=by unfold dest;rw [record_value,N,W,O]
  let s:=span_ k;let off:=offset k
  have row:=NativeGraphCounter.filled w dest dest (.read slot_) t z le_rfl
  simp only [code,Family.rows,rows_append,view_ofFn,answer]
  apply congrArg List.ofFn;funext i
  have ij:i.val<j.w:=i.isLt
  have adr:slot_.eval (extend t i.val)=(k+k)+s*i.val+off:=by
    unfold slot_;rw [trace_position,record_value,Term.lifted,Term.lifted,index_value,N,O]
    dsimp only [off,offset,s];omega
  have before:(k+k)+s*i.val+off<dest.eval t:=by
    have mul:s*(i.val+1)≤s*j.w:=Nat.mul_le_mul_left s ij
    have h:off<s:=offset_lt _
    rw [Nat.mul_succ] at mul;rw [end_];change (k+k)+s*i.val+off<(k+k)+s*j.w;omega
  apply (row.2 i.val i.isLt).trans
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change (slot_.eval (extend t i.val)<dest.eval t ∧ z (slot_.eval (extend t i.val))=true)↔bitAt j.modulus j.argument j.parameter i.val=true
  rw [adr,and_iff_right before]
  have value_:z ((k+k)+s*i.val+off:ℕ)=bitAt j.modulus j.argument j.parameter i.val:=got.2 i.val ij
  rw [value_]

theorem printed:Prints source answer:=by
  obtain ⟨D,o,F,A,e,run_,show_⟩:=PermissionExposedSliceFile.ordinary code (by decide:2≤252) dest w
  apply (copy source).raw run_;intro j
  exact (show_ (v j) (payload j)).trans (output j)

theorem exactly (j:Job) (i:Fin j.w):
    (answer j)[i.val]'(by simp [answer])=bit (pointValue j.modulus (entry j.parameter) (entry j.argument) j.w i):=by
  simp only [answer,List.getElem_ofFn,bitAt,point_value,chart_word]

end Paper7.NormalBarrier.BinaryModulus.Physical.Probe
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Probe.printed
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Probe.exactly

