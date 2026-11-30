import Paper7.NativeDfsPacketIteration

namespace Paper7.NativeDfsPacket.Iteration
open NativeBinary FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Polynomial

structure State (S:Shape k) (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
    {n:ℕ} (degree:f.natDegree=n+1) (bs cs:List Bool) (j:ℕ)
    (z:AlgebraWord f (S.word.eval v) (S.ell.eval v)) (m:ℤ→Bool):Prop where
  payload:view m 1 (S.payload.eval v)=bs
  common:view m (S.front.eval v) (S.common.eval v)=cs
  mask:view m (S.mask.eval v) (S.guesses.eval v)=BitStream.low (S.guesses.eval v) j []
  sum_:rep f hm degree m (S.acc.eval v) z

namespace Shape
theorem added (S:Shape k) (F:Family p) (args:Fin p→Term k) (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
    {n:ℕ} (degree:f.natDegree=n+1) (nd:S.degree.eval v=n) (bs cs:List Bool) (j:ℕ)
    (x y:AlgebraWord f (S.word.eval v) (S.ell.eval v)) (m:ℤ→Bool) (st:State S v f hm degree bs cs j x m)
    (actual:rep f hm degree (rows 0 (NativeBinary.memory (cs++BitStream.low (S.guesses.eval v) j []++bs))
      (F.rows (Family.Window.args args v))) (S.result.eval v) y):
    let m₁:=rows 0 m (S.assemble.rows v);let m₂:=rows 0 m₁ ((S.invoke F args).rows v);let m₃:=rows 0 m₂ (S.add.rows v)
    (∀i:ℕ,i<S.acc.eval v→m₃ i=m i) ∧ rep f hm degree m₃ (S.acc.eval v) (x+y):=by
  let w:=S.word.eval v;let ell:=S.ell.eval v;let W:=NativeJetStore.size w ell (n+1)
  let ac:=S.acc.eval v;let it:=S.item.eval v;let bf:=S.buffer.eval v;let base:=S.base.eval v
  let m₁:=rows 0 m (S.assemble.rows v);let m₂:=rows 0 m₁ ((S.invoke F args).rows v);let m₃:=rows 0 m₂ (S.add.rows v)
  have ⟨_,_,_,_,sw,ix,bx,_,top⟩:=values S v;rw [nd] at sw
  have ai:ac+W=it:=(congrArg (ac+·) sw.symm).trans ix.symm
  have ib:it+W=bf:=(congrArg (it+·) sw.symm).trans bx.symm
  have high:bf≤base:=by change S.buffer.eval v≤S.base.eval v;rw [top];exact Nat.le_add_right _ _
  have aci:ac≤ it:=Nat.le.intro ai
  have itb:it≤bf:=Nat.le.intro ib
  have source_:=assembled S v m bs cs _ st.payload st.common st.mask
  let ys:=cs++BitStream.low (S.guesses.eval v) j []++bs
  have len:S.inputSize.eval v=ys.length:=by
    have e:=congrArg List.length source_.2;simpa only [view_length] using e
  have call:=NativeFamilyJetCall.value F args S.word S.ell S.degree S.inputSize S.buffer S.base S.result S.item
    v f hm degree nd m₁ ys y len top.symm.le source_.2 (ib.le.trans high) actual
  have below (i:ℕ) (hi:i< it):m₂ i=m i:=(call.1 i (hi.trans_le (itb.trans high)) (Or.inl hi)).trans (source_.1 i (hi.trans_le itb))
  have cur:=unchanged f hm degree x below ai.le st.sum_
  have add_:=NativeJetStore.linear_value f hm degree true m₂ ac it ac bf x y
    (ai.le.trans (itb.trans (Nat.le_succ _))) (ib.le.trans (Nat.le_succ _)) (ai.le.trans (itb.trans (Nat.le_succ _))) cur call.2
  have rowId:S.add.rows v=NativeJetStore.linear true w ell (n+1) ac it ac bf:=by
    rw [add,NativeJetStore.linear_rows];rw [show ((S.degree.plus (.constant 1)).eval v)=n+1 from congrArg (·+1) nd]
  dsimp only;rw [rowId]
  exact ⟨fun i hi=>(add_.1 i ((hi.trans_le (aci.trans itb)).le) (Or.inl hi)).trans (below _ (hi.trans_le aci)),add_.2⟩

end Shape
end Paper7.NativeDfsPacket.Iteration
#print axioms Paper7.NativeDfsPacket.Iteration.Shape.added
