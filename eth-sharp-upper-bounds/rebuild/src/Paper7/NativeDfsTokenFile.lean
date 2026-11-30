import Paper7.NativeDfsTokenWord
import Paper7.NativeDfsChildFileMeaning

/-! One ordinary file transducer converts any fixed-width alphabet to
variable finite strings. Partial records have a total bounded runtime. -/
noncomputable section
namespace Paper7.NativeDfsTokenScan
open NativeBinary NativePhysicalSlots.Stream NativeDfsNetwork.Scan WordSimulation.MultiTape Streaming CounterCode.Stmt.Emitter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitBlocks.Boundary.Emit

theorem converted (A:Alphabet α w) (hw:0<w) (send:α→List Bool) (N:Term k) (ts:List α)
    (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (n:N.eval v=w*ts.length)
    (bound:N.eval v<U) (room:N.eval v≤C)
    (src:view m 0 (ts.flatMap (spell A)).length=ts.flatMap (spell A)):
    text_ U m C (stream A send N) v=ts.flatMap send:=by
  let size:=ts.length;let inner:=bits ((.constant w:Term (k+2)).times index) w (fun xs=>literal (send (read_ A xs)))
  have small:size≤N.eval v:=by rw [n];exact Nat.le_mul_of_pos_left _ hw
  have number (j:ℕ) (_hj:j<U):
      (PermissionBareRecordRelation.Rel.pure_ (.eq ((.constant w:Term (k+1)).times index) N.up)).holds (extend v j) m C↔j=size:=by
    change ((.constant w:Term (k+1)).times index).eval (extend v j)=N.up.eval (extend v j)↔_
    rw [Term.times_value,index_value,Term.lifted,n];exact Nat.mul_left_cancel_iff hw
  have pick:=selected_ _ (times index inner) U m C size v (small.trans_lt bound) number
  change text_ U m C (select_ _ (times index inner)) v=_
  rw [pick,repeat_ _ _ _ _ _ _ (by rw [index_value];omega),index_value]
  let applyAt:=fun j=>text_ U m C inner (extend (extend v size) j)
  have one (i:Fin size):applyAt i.val=send (ts.get i):=by
    let env:=extend (extend v size) i.val;let pos:Term (k+2):=(Term.constant w).times index
    have addr:pos.eval env=w*i.val:=by rw [show pos=(Term.constant w).times index from rfl,Term.times_value,index_value];rfl
    have end_:w*i.val+w≤w*ts.length:=by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left w i.isLt
    have seen:=data_cell A ts m 0 src i
    rw [Nat.zero_add] at seen
    change text_ U m C (bits pos w _) env=_
    rw [bit_word pos w _ U env m C (by rw [addr];omega),addr,seen,recognized,literal_]
  change NativeMoment.blocks size applyAt=ts.flatMap send
  rw [region,NativeDfsNetwork.Scan.cells];apply congrArg List.flatten;apply congrArg List.ofFn;funext i;exact one i

theorem ordinary (A:Alphabet α w) (hw:0<w) (send:α→List Bool):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
      ∀ts:List α,f (Fields.word (ts.flatMap (spell A)))=Fields.word (ts.flatMap send):=by
  let N:Term 1:=.var 0;let U:=N.plus (.constant 1)
  obtain ⟨D,o,f,C,e,run_,source⟩:=plain_plan .empty (stream A send N) U N
  refine ⟨D,o,f,C,e,run_,?_⟩;intro ts
  let xs:=ts.flatMap (spell A);let v:=fun _:Fin 1=>xs.length
  have length_:N.eval v=w*ts.length:=data_length A ts
  have step_:=source (Fields.word xs) (show 0<xs.length+1 from Nat.zero_lt_succ _)
  rw [Fields.bits_word] at step_
  have out:=converted A hw send N ts (xs.length+1) v (memory xs) xs.length length_ (Nat.lt_succ_self _) le_rfl (memory_view xs)
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (step_.trans out))

end Paper7.NativeDfsTokenScan
#print axioms Paper7.NativeDfsTokenScan.ordinary
