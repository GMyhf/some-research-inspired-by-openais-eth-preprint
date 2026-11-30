import Paper7.NormalBarrierTracePhysicalSliceFile
import Paper7.NativeBinaryEqualityTemplate

/-! Equality of bounded numeric registers is decided by an entire actual
word comparison. The vote uses only increasing physical counters, whose
difference is its cancellation score. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Voting
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem mask_inj {w a b:ℕ} (ha:a<2^w) (hb:b<2^w):mask w a=mask w b ↔ a=b:=by
  constructor
  · intro same
    let m:=memory (mask w a)
    have va:view m 0 w=mask w a:=by simpa only [size] using memory_view (mask w a)
    have vb:=va.trans same
    apply Nat.eq_of_testBit_eq;intro i
    by_cases lt:i<w
    · exact ((bit_view m 0 w a).mp va ⟨i,lt⟩).symm.trans ((bit_view m 0 w b).mp vb ⟨i,lt⟩)
    · have pow_:2^w≤2^i:=Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (ha.trans_le pow_),Nat.testBit_lt_two_pow (hb.trans_le pow_)]
  · exact fun eq=>eq ▸ rfl

theorem equal_words {α:Type} (src:α→Word) (w a b:α→ℕ)
    (left:Prints src (fun x=>mask (w x) (a x))) (right:Prints src (fun x=>mask (w x) (b x)))
    (small:∀x,a x<2^w x ∧ b x<2^w x):Prints src (fun x=>[decide (a x=b x)]):=by
  let W:Term 1:=.var 0;let V:=fun (x:α) (_:Fin 1)=>w x
  let words:=fun x=>mask (w x) (a x)++mask (w x) (b x)
  let K:=equalTemplate W (.constant 0) W (W.plus W)
  have len:=left.length_.congr (fun x=>congrArg tally (size (w x) (a x)))
  have framed:=Files.frame src (by decide:1≤252) V words (fun _=>len) (left.append right)
  obtain ⟨D,o,F,A,e,clk,ret⟩:=PermissionExposedSliceFile.ordinary K (by decide:1≤252) (W.plus W) (.constant 1)
  apply framed.raw clk;intro x
  let z:=w x;let xs:=mask z (a x);let ys:=mask z (b x);let m:=memory (xs++ys)
  have pieces:=view_split m 0 xs ys (memory_view (xs++ys))
  have hx:xs.length=z:=size ..;have hy:ys.length=z:=size ..
  rw [hx,hy,Nat.zero_add] at pieces
  have value_:rows 0 m (equalRows z 0 z (z+z)) (z+z:ℕ)=decide (a x=b x):=by
    rw [equal_value _ _ _ _ _ (by omega) le_rfl,pieces.1,pieces.2]
    apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,decide_eq_true_eq];exact mask_inj (small x).1 (small x).2
  apply (ret (V x) (words x)).trans
  change [rows 0 m ((equalTemplate W (.constant 0) W (W.plus W)).rows (V x)) (z+z:ℕ)]=_
  rw [equal_printed];exact congrArg List.singleton value_
end Paper7.NormalBarrier.BinaryModulus.Physical.Voting
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.equal_words

