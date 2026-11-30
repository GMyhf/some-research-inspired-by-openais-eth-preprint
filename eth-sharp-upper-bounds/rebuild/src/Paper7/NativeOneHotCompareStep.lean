import Paper7.NativePublicEquality

/-! One physical step conjoins a one-hot cell with an actual binary
field comparison and joins the result into a real accumulated bit. -/
namespace Paper7.NativeOneHotCompare
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def scratch (cap:Term k):Term k:=cap.plus (.constant 1)
def step (s candidate field oneHot acc cap:Term k):Family k:=
  .seq (NativePublicEquality.code s candidate field cap)
    (.seq (gateTemplate oneHot (NativePublicEquality.flag s candidate cap) (scratch cap) (· && ·))
      (gateTemplate acc (scratch cap) acc (· || ·)))

theorem step_value (s candidate field oneHot acc cap:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (fits:field.eval v+s.eval v+1≤cap.eval v+1)
    (oneFit:oneHot.eval v≤cap.eval v) (accFit:acc.eval v≤cap.eval v):
    let out:=rows 0 m ((step s candidate field oneHot acc cap).rows v)
    out (acc.eval v)=(m (acc.eval v) || (m (oneHot.eval v) &&
      decide (view m (field.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) (candidate.eval v) []).reverse))) ∧
    ∀j:ℕ,j≤cap.eval v → j≠acc.eval v → out j=m j:=by
  let mid:=rows 0 m ((NativePublicEquality.code s candidate field cap).rows v)
  have checked:=NativePublicEquality.value s candidate field cap v m fits
  let next_:=writeRow 0 mid (gate (oneHot.eval v) ((NativePublicEquality.flag s candidate cap).eval v)
    (cap.eval v+1) (· && ·))
  have before (j:ℕ) (hj:j≤cap.eval v):next_ j=m j:=by
    dsimp only [next_]
    rw [gate_value,if_neg (by omega)]
    exact checked.2 j hj
  have val:next_ (cap.eval v+1:ℕ)=(m (oneHot.eval v) &&
      decide (view m (field.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) (candidate.eval v) []).reverse)):=by
    dsimp only [next_]
    rw [gate_value,if_pos rfl]
    exact congrArg₂ Bool.and (checked.2 _ oneFit) checked.1
  dsimp only
  simp only [step,Family.rows,rows_append,gateTemplate,Term.eval,rows,scratch,Term.plus,Bin.eval]
  constructor
  · change writeRow 0 next_ (gate (acc.eval v) (cap.eval v+1) (acc.eval v) (· || ·)) (acc.eval v)=_
    rw [gate_value,if_pos rfl,before _ accFit,val]
  · intro j hj ne
    change writeRow 0 next_ (gate (acc.eval v) (cap.eval v+1) (acc.eval v) (· || ·)) j=_
    rw [gate_value,if_neg (by omega)]
    exact before j hj

#print axioms step_value
end Paper7.NativeOneHotCompare
