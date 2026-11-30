import Paper7.NativeMonicArray

namespace Paper7.NativeMonicArray
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision

theorem executed (w n coeff data len dst count:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (c:Fin (n.eval v+1)→ℤ) (z:ℕ→ℕ→ℤ)
    (cf:coeff.eval v+w.eval v*(n.eval v+1)≤dst.eval v)
    (df:data.eval v+(w.eval v*len.eval v)*count.eval v≤dst.eval v)
    (cb:∀i:Fin (n.eval v+1),view m (coeff.eval v+w.eval v*i.val) (w.eval v)=encode (w.eval v) (c i:Word (w.eval v)))
    (zb:∀j<count.eval v,∀i<len.eval v,view m (data.eval v+(w.eval v*len.eval v)*j+w.eval v*i) (w.eval v)=
      encode (w.eval v) (z j i:Word (w.eval v))):
    let out:=rows 0 m ((family w n coeff data len dst count).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      ∀t,t<count.eval v → ∀i:Fin (n.eval v+1),view out (dst.eval v+(w.eval v*(n.eval v+1))*t+w.eval v*i.val) (w.eval v)=
        encode (w.eval v) (NativeMonicHorner.reduce c ((List.range (len.eval v)).map (z t)) i:Word (w.eval v)):=by
  exact computed w n coeff data len dst count v m c z cf df cb zb (count.eval v) le_rfl

end Paper7.NativeMonicArray
#print axioms Paper7.NativeMonicArray.executed
