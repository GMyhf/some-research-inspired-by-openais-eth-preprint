import Paper7.NativePublicEquality

/-! Compare a real field with the public current code and copy the
computed equality bit into the frequency array. -/
namespace Paper7.NativeFrequency
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def step (s candidate field dest cap:Term k):Family k:=
  .seq (NativePublicEquality.code s candidate field cap)
    (gateTemplate (NativePublicEquality.flag s candidate cap) (.constant 0) dest (fun x _=>x))

theorem step_value (s candidate field dest cap:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (fits:field.eval v+s.eval v+1≤cap.eval v+1):
    let out:=rows 0 m ((step s candidate field dest cap).rows v)
    out (dest.eval v)=decide (view m (field.eval v) (s.eval v+1)=
      (BitStream.low (s.eval v+1) (candidate.eval v) []).reverse) ∧
      ∀j:ℕ,j≤cap.eval v → j≠dest.eval v → out j=m j:=by
  let mid:=rows 0 m ((NativePublicEquality.code s candidate field cap).rows v)
  have checked:=NativePublicEquality.value s candidate field cap v m fits
  dsimp only
  simp only [step,Family.rows,rows_append,gateTemplate,Term.eval,rows]
  constructor
  · change writeRow 0 mid (gate ((NativePublicEquality.flag s candidate cap).eval v) 0
      (dest.eval v) (fun x _=>x)) (dest.eval v)=_
    rw [gate_value,if_pos rfl]
    exact checked.1
  · intro j hj ne
    change writeRow 0 mid (gate ((NativePublicEquality.flag s candidate cap).eval v) 0
      (dest.eval v) (fun x _=>x)) j=_
    rw [gate_value,if_neg (by omega)]
    exact checked.2 j hj

#print axioms step_value
end Paper7.NativeFrequency
