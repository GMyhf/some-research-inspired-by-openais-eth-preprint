import Paper7.PrecisionTransportRatiosProgram
import Paper7.PrecisionTransportRatioHeight
import Paper7.PrecisionTransportScaledWords
import Paper7.NativeGraphOriginalSize

/-! The original active graph header is sufficient for both emitted
integer records, their true signed interpretation and all public pole
and scalar computations. Each selected Taylor index has a finite
physical record of explicitly bounded length. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile
open NativeHermiteMachine NativeHermiteMachine.Mesh NativeHermiteMachine.Coefficients NativeMesh
  NativeDfsSchedule.Point.Menu NativeBinary FinitePrecision HermiteEmitter NativeGraphQuery
  WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages TruncatedProbeMenu
open scoped BigOperators Classical
abbrev bitWidth {a u M:ℕ} (i:Index a u M):=outputWidth (2^(a+1)) (h M u*u) a*count (h M u) i.1
theorem actual_max (a u M:ℕ):meshMax a u M bitWidth=budget a u M:=by
  apply max_correct;intro i;have h:=heights (M:=M) i.1 i.2;dsimp only at h;exact ⟨(Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_lt h.1,(Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_lt h.2⟩
abbrev source_ {a u M:ℕ} (i:Index a u M):=RawFamily.binarySource (by decide:7≤252) (dimensions a u (h M u) i.1.val.val i.2.val (count (h M u) i.1)) []
theorem wire_length {a u M:ℕ} (i:Index a u M):
    (source_ i).1≤8*(4*2^(a+1)+u+h M u+2*(h M u*u)+1):=by
  have jr:i.2.val<count (h M u) i.1:=i.2.isLt;have lo:=bounded_order a u (h M u) (number i.1).val
  rw [chosen_order] at lo
  have t:i.1.val.val<2^(a+1):=ZMod.val_lt _
  have al:a≤2^(a+1):=(Nat.lt_two_pow_self (n:=a)).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have top:2^a≤2^(a+1):=Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  rw [source_,wire_size];change 8*((0+2^a+a+u+h M u+i.1.val.val+i.2.val+count (h M u) i.1)+0+1)≤_
  apply Nat.mul_le_mul_left;omega
theorem records:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀{a u M:ℕ} (i:Index a u M),
      let bits:=Fields.bits (f (source_ i));let W:=bitWidth i
      (readSigned W (bits.take W),readSigned W (bits.drop W))=(left (M:=M) i.1 i.2.val,right (M:=M) i.1 i.2.val) ∧
      evaluatedPole W (readSigned W (bits.take W)) (readSigned W (bits.drop W))=pole (coefficient M i.1 i.2):=by
  obtain ⟨D,o,f,A,e,clk,run_⟩:=PublicFile.ordinary
  refine ⟨D,o,f,A,e,clk,?_⟩;intro a u M i bits W
  let x:=left (M:=M) i.1 i.2.val;let y:=right (M:=M) i.1 i.2.val
  have file:bits=encode W (x:Word W)++encode W (y:Word W):=run_ i.1 i.2
  have height:=heights (M:=M) i.1 i.2;have len: (encode W (x:Word W)).length=W:=encode_length _
  rw [file,List.take_left' len,List.drop_left' len,read_word W x height.1,read_word W y height.2]
  have sx:x.natAbs<2^W:=(Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_lt height.1
  have sy:y.natAbs<2^W:=(Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_lt height.2
  exact ⟨rfl,(computed W x y (nonzero _ _) sx sy).trans (congrArg pole (ratio i.1 i.2).symm)⟩
end Paper7.NativeRow.PublicFile
#print axioms Paper7.NativeRow.PublicFile.actual_max
#print axioms Paper7.NativeRow.PublicFile.records
