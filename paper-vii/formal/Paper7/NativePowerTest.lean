import Paper7.NativeRootLoop
import Paper7.NativeWordEquality

namespace Paper7.NativePowerTest
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def rootAt (w L c:Term h):Term h:=NativeRootMachine.position w c L
def powerAt (w L c:Term h):Term h:=(rootAt w L c).plus w
def resultAt (w L c:Term h):Term h:=(powerAt w L c).plus w
def program (w L k n c:Term h):Family h:=
  .seq (NativeRootMachine.program w L k n c)
    (.seq (NativeWordNaturalPower.program w k (rootAt w L c) (powerAt w L c) (resultAt w L c))
      (equalTemplate w (powerAt w L c) n (resultAt w L c)))

theorem tested (w L k n c:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (width:L.eval v*L.eval v+1≤w.eval v) (degree:k.eval v≤L.eval v)
    (nf:n.eval v+w.eval v≤c.eval v) (nfit:N<2^w.eval v)
    (nn:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((program w L k n c).rows v)
    (∀i:ℕ,i<c.eval v → out i=m i) ∧
      out ((resultAt w L c).eval v)=decide ((NativeAKS.rootSearch N (k.eval v) (L.eval v) 0)^k.eval v=N):=by
  have rv:(rootAt w L c).eval v=c.eval v+(6*w.eval v+7)*L.eval v:=NativeRootMachine.position_value ..
  have pv:(powerAt w L c).eval v=(rootAt w L c).eval v+w.eval v:=rfl
  have ov:(resultAt w L c).eval v=(powerAt w L c).eval v+w.eval v:=rfl
  let first:=rows 0 m ((NativeRootMachine.program w L k n c).rows v)
  let second:=rows 0 first ((NativeWordNaturalPower.program w k (rootAt w L c) (powerAt w L c) (resultAt w L c)).rows v)
  have root:=NativeRootMachine.computed w L k n c v m N width degree nf nfit nn
  have power:=NativeWordNaturalPower.powered w k (rootAt w L c) (powerAt w L c) (resultAt w L c) v first
    (NativeAKS.rootSearch N (k.eval v) (L.eval v) 0) (by rw [pv]) (by rw [ov]) root.2
  have bound:NativeAKS.rootSearch N (k.eval v) (L.eval v) 0<2^L.eval v:=by
    simpa only [Nat.zero_add] using (NativeAKS.root_bounded N (k.eval v) (L.eval v) 0).2
  have powerFit:(NativeAKS.rootSearch N (k.eval v) (L.eval v) 0)^k.eval v<2^w.eval v:=
    (NativeAKS.bounded_power _ _ _ bound degree).trans_le (Nat.pow_le_pow_right (by decide) width)
  have old:∀i:ℕ,i<c.eval v → second i=m i:=fun i hi=>(power.1 i (by omega)).trans (root.1 i hi)
  have nnow:view second (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view m second (c.eval v) _ _ old nf).trans nn
  have cmp:=NativeWordEquality.compared w (powerAt w L c) n (resultAt w L c) v second
    ((NativeAKS.rootSearch N (k.eval v) (L.eval v) 0)^k.eval v) N (by rw [ov]) (by omega)
    powerFit nfit power.2 nnow
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(cmp.1 i (by omega)).trans (old i hi),cmp.2⟩

end Paper7.NativePowerTest
#print axioms Paper7.NativePowerTest.tested
