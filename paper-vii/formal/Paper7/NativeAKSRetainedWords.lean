import Paper7.NativeAKSBinaryInput

namespace Paper7.NativeAKSBinaryInput
open NativeAKS NativeBinary NativeAKSMachine WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem data_checked (L:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ) (size:N<2^L.eval v)
    (raw:view m 0 (L.eval v)=(BitStream.low (L.eval v) N []).reverse):
    let out:=rows 0 m ((program L).rows v)
    (∀i:ℕ,i<L.eval v → out i=m i) ∧ out ((outputT L).eval v)=decide N.Prime ∧
      view out (L.eval v) ((widthT L).eval v)=BitStream.low ((widthT L).eval v) N []:=by
  have ov:(outputT L).eval v=L.eval v+(widthT L).eval v:=rfl
  let start:=rows 0 m ((prepare L).rows v)
  have input:=prepared L v m N size raw
  have exponent:view start 0 (L.eval v)=(BitStream.low (L.eval v) N []).reverse:=
    (below_view m start (L.eval v) _ _ input.1 (by omega)).trans raw
  have run_:=NativeAKSPrimalityGuard.checked L L (Term.constant 0) (outputT L) v start N size
    (by rw [ov]) (by change 0+L.eval v≤_;omega) input.2 exponent
  have data: view (rows 0 start ((NativeAKSPrimalityGuard.program L L (.constant 0) (outputT L)).rows v))
      (L.eval v) ((widthT L).eval v)=BitStream.low ((widthT L).eval v) N []:=
    (below_view start _ ((outputT L).eval v) _ _ run_.1 (by rw [ov])).trans input.2
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(run_.1 i (by omega)).trans (input.1 i hi),run_.2,data⟩

theorem short_word (a W w N:ℕ) (m:ℤ→Bool) (small:w≤W)
    (raw:view m a W=BitStream.low W N []):view m a w=BitStream.low w N []:=by
  apply (low_at ..).mpr
  intro i
  exact (low_at ..).mp raw ⟨i.val,i.isLt.trans_le small⟩

end Paper7.NativeAKSBinaryInput
#print axioms Paper7.NativeAKSBinaryInput.data_checked
