import Paper7.NativeWordNewtonLoop
import Paper7.NativeConvPairProgram

namespace Paper7.NativeWordNewton
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def oneAt (w d:Term h):Term h:=d.plus w
def twoAt (w d:Term h):Term h:=d.plus ((.constant 2:Term h).times w)
def accumulator (w d:Term h):Term h:=d.plus ((.constant 3:Term h).times w)
def work (w d:Term h):Term h:=d.plus ((.constant 4:Term h).times w)
def prepare (w d:Term h):Family h:=
  .seq (NativeConvPairLoop.initial w d)
    (.seq (NativeRadixEvaluate.powerWord (.constant 1) w (twoAt w d))
      (copyTemplate w (oneAt w d) (accumulator w d)))

theorem initialized (w d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((prepare w d).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧
      view out (d.eval v) (w.eval v)=encode (w.eval v) 0 ∧
      view out ((oneAt w d).eval v) (w.eval v)=encode (w.eval v) 1 ∧
      view out ((twoAt w d).eval v) (w.eval v)=encode (w.eval v) 2 ∧
      view out ((accumulator w d).eval v) (w.eval v)=encode (w.eval v) 1:=by
  have ov:(oneAt w d).eval v=d.eval v+w.eval v:=rfl
  have tv:(twoAt w d).eval v=d.eval v+2*w.eval v:=by simp only [twoAt,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have av:(accumulator w d).eval v=d.eval v+3*w.eval v:=by simp only [accumulator,Term.plus,Term.eval,Bin.eval,Term.times_value]
  let s1:=rows 0 m ((NativeConvPairLoop.initial w d).rows v)
  let s2:=rows 0 s1 ((NativeRadixEvaluate.powerWord (.constant 1) w (twoAt w d)).rows v)
  have seed:=NativeConvPairLoop.initialized w d v m
  have power:=NativeRadixEvaluate.power_written (.constant 1:Term h) w (twoAt w d) v s1
  have zero2:view s2 (d.eval v) (w.eval v)=encode (w.eval v) 0:=by
    have h:=(below_view s1 s2 ((twoAt w d).eval v) _ _ power.2 (show d.eval v+w.eval v≤(twoAt w d).eval v by omega)).trans seed.2.1
    simpa only [encode,ZMod.val_zero] using h
  have one2:view s2 ((oneAt w d).eval v) (w.eval v)=encode (w.eval v) 1:=by
    have h:=(below_view s1 s2 ((twoAt w d).eval v) _ _ power.2 (show d.eval v+w.eval v+w.eval v≤(twoAt w d).eval v by omega)).trans seed.2.2
    rw [ov]
    exact h.trans (by simpa only [Nat.cast_one] using (encode_cast (w.eval v) 1).symm)
  have two2:view s2 ((twoAt w d).eval v) (w.eval v)=encode (w.eval v) 2:=by
    have h:view s2 ((twoAt w d).eval v) (w.eval v)=BitStream.low (w.eval v) 2 []:=by
      simpa only [Term.eval,pow_one] using power.1
    exact h.trans (by simpa only [Nat.cast_ofNat] using (encode_cast (w.eval v) 2).symm)
  have old:∀i:ℕ,i<d.eval v → s2 i=m i:=fun i hi=>(power.2 i (by omega)).trans (seed.1 i hi)
  simp only [prepare,Family.rows,rows_append,copy_template]
  exact ⟨fun i hi=>(copy_other _ _ _ _ s2 (Or.inl (by omega))).trans (old i hi),
    (NativeEuclidRound.copied_else _ _ _ _ _ s2 (Or.inl (by omega))).trans zero2,
    (NativeEuclidRound.copied_else _ _ _ _ _ s2 (Or.inl (by omega))).trans one2,
    (NativeEuclidRound.copied_else _ _ _ _ _ s2 (Or.inl (by omega))).trans two2,
    (copy_value _ _ _ s2 (Or.inl (by omega))).trans one2⟩

end Paper7.NativeWordNewton
#print axioms Paper7.NativeWordNewton.initialized
