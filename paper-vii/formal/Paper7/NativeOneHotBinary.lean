import Paper7.NativeSmallBinary
import Paper7.NativeOneHotParameter

/-! A computed one-hot residue is turned into an actual full-width
binary operand. Selection, digit production, and copying are all
ordinary fixed loops on the same memory. -/
namespace Paper7.NativeOneHotBinary
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation

def continuation (s work dst:Term k):Family (k+1):=
  NativeSmallBinary.into s.up (ResidueSlices.index k) work.up dst.up

def code (s q bank dst work:Term k):Family k:=
  NativeOneHotParameter.code (continuation s work dst) q work
    (.bit (bank.up.plus (ResidueSlices.index k)))

theorem written (s q bank dst work:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:ℕ)
    (xq:x<q.eval v) (bankFit:bank.eval v+q.eval v≤dst.eval v)
    (space:dst.eval v+(s.eval v+1)≤work.eval v)
    (flags:∀j<q.eval v,m (bank.eval v+j:ℕ)=decide (j=x)):
    let out:=rows 0 m ((code s q bank dst work).rows v)
    view out (dst.eval v) (s.eval v+1)=BitStream.low (s.eval v+1) x [] ∧
      ∀j:ℕ,j<dst.eval v→ out j=m j:=by
  let F:=continuation s work dst
  let cap:=(NativeOneHotParameter.flagBase F q work).eval v
  have limit:work.eval v<cap:=NativeFieldChoice.live_bound F q work v
  have selected_:=NativeOneHotParameter.chosen F q work
    (.bit (bank.up.plus (ResidueSlices.index k))) v m x xq (by
      intro j hj
      change (bank.up.plus (ResidueSlices.index k)).eval (extend v j)<cap
      simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last]
      omega) (by
      intro j hj
      simp only [UniformTableau.bit_value,Term.plus,Term.eval,Bin.eval,Term.lifted,
        ResidueSlices.index,extend,Fin.lastCases_last]
      exact flags j hj)
  have actual:=NativeSmallBinary.written s.up (ResidueSlices.index k) work.up dst.up (extend v x) m
    (by simpa only [Term.lifted] using space)
  simp only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] at actual
  refine ⟨?_,?_⟩
  · apply Eq.trans ?_ actual.1
    apply view_congr
    intro j hj
    exact selected_ (dst.eval v+j) (by change dst.eval v+j<cap;omega)
  · intro j hj
    exact (selected_ j (by change j<cap;omega)).trans (actual.2 j hj)

end Paper7.NativeOneHotBinary
#print axioms Paper7.NativeOneHotBinary.written
