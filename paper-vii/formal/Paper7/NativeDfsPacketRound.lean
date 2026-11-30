import Paper7.NativeDfsPacketAddition

namespace Paper7.NativeDfsPacket.Iteration
open NativeBinary FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh
open scoped Polynomial

theorem keep_word (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a:ℕ} {m out:ℤ→Bool} (x:AlgebraWord f w ell)
    (kept:∀i:ℕ,a ≤ i → i < a+NativeJetStore.size w ell (n+1)→ out i=m i)
    (old:rep f hm degree m a x):rep f hm degree out a x:=by
  intro r k hr hk;apply Eq.trans _ (old r k hr hk);apply view_congr
  intro i hi
  have bounds:=after w a _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hr hk)
  change a+w*(r*(n+1)+k)+w≤a+NativeJetStore.size w ell (n+1) at bounds
  apply kept <;>unfold slot <;>omega

namespace Shape
theorem stepped (S:Shape k) (F:Family p) (args:Fin p→Term k) (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
    {n:ℕ} (degree:f.natDegree=n+1) (nd:S.degree.eval v=n) (bs cs:List Bool) (j:ℕ)
    (x y:AlgebraWord f (S.word.eval v) (S.ell.eval v)) (m:ℤ→Bool) (st:State S v f hm degree bs cs j x m)
    (small:j<2^(S.guesses.eval v)) (actual:rep f hm degree
      (rows 0 (NativeBinary.memory (cs++BitStream.low (S.guesses.eval v) j []++bs)) (F.rows (Family.Window.args args v))) (S.result.eval v) y):
    let out:=rows 0 m ((S.body F args).rows v)
    out 0=decide (j+1=2^(S.guesses.eval v)) ∧ State S v f hm degree bs cs (j+1) (x+y) out:=by
  let w:=S.word.eval v;let ell:=S.ell.eval v;let R:=S.guesses.eval v
  let a:=S.mask.eval v;let ac:=S.acc.eval v;let it:=S.item.eval v;let bf:=S.buffer.eval v
  let m₁:=rows 0 m (S.assemble.rows v);let m₂:=rows 0 m₁ ((S.invoke F args).rows v);let m₃:=rows 0 m₂ (S.add.rows v);let out:=rows 0 m₃ (S.advance.rows v)
  have ⟨_,fr,ma,ac_,sw,ix,bx,_,_⟩:=values S v;rw [nd] at sw
  have R_:a+R=ac:=ac_.symm
  have it_:ac+NativeJetStore.size w ell (n+1)=it:=(congrArg (ac+·) sw.symm).trans ix.symm
  have b_:it≤bf:=(Nat.le_add_right (S.item.eval v) _).trans bx.symm.le
  have a0:0<a:=by unfold a;rw [ma,fr];omega
  have bound:ac≤bf:=(Nat.le.intro it_).trans b_
  have before:=added S F args v f hm degree nd bs cs j x y m st actual
  have cur:Mask m₃ bf a (character R j):=by
    intro i;have h:a+i.val<ac:=by rw [←R_];exact Nat.add_lt_add_left i.isLt _
    refine ⟨h.trans_le bound,(before.1 _ h).trans (((bit_view _ _ _ _).mp st.mask i).trans (character_bit R j i).symm)⟩
  have inc:=incremented S.guesses S.mask S.buffer v m₃ R j rfl small a0 (R_.le.trans bound) cur
  have old_ (i:ℕ) (nz:i≠0) (hi:i<a):out i=m i:=
    (inc.2.2 i (hi.trans_le ((Nat.le.intro R_).trans bound)) nz (Or.inl hi)).trans
      (before.1 i (hi.trans_le (Nat.le.intro R_)))
  have pay_:view out 1 (S.payload.eval v)=bs:=by
    apply Eq.trans _ st.payload;apply view_congr;intro i hi
    apply old_ <;>dsimp [a] <;>omega
  have com_:view out (S.front.eval v) (S.common.eval v)=cs:=by
    apply Eq.trans _ st.common;apply view_congr;intro i hi
    apply old_ <;>dsimp [a] <;>omega
  have mk:view out a R=BitStream.low R (j+1) []:=by
    apply (bit_view ..).mpr;intro i;exact (inc.2.1 i).2.trans (character_bit R _ i)
  have reg_:rep f hm degree out ac (x+y):=by
    apply keep_word f hm degree _ _ before.2
    intro i lo hi;change i<ac+NativeJetStore.size w ell (n+1) at hi;rw [it_] at hi
    have pos_:0<ac:=a0.trans_le (Nat.le.intro R_)
    exact inc.2.2 i (hi.trans_le b_) (by omega) (Or.inr (R_.le.trans lo))
  have answer:out 0=decide (j+1=2^R) ∧ State S v f hm degree bs cs (j+1) (x+y) out:=
    ⟨inc.1,pay_,com_,mk,reg_⟩
  simpa only [body,Family.rows,rows_append] using answer

end Shape
end Paper7.NativeDfsPacket.Iteration
#print axioms Paper7.NativeDfsPacket.Iteration.Shape.stepped
