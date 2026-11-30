import Paper7.NativeCyclicWords

namespace Paper7.NativeWordEquality
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem compared (w a b dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (af:a.eval v+w.eval v≤dst.eval v) (bf:b.eval v+w.eval v≤dst.eval v)
    (xf:x<2^w.eval v) (yf:y<2^w.eval v)
    (ax:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x [])
    (by_:view m (b.eval v) (w.eval v)=BitStream.low (w.eval v) y []):
    let out:=rows 0 m ((equalTemplate w a b dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out (dst.eval v)=decide (x=y):=by
  rw [equal_printed]
  refine ⟨equal_old _ _ _ _ m af bf,?_⟩
  rw [equal_value _ _ _ _ m af bf,ax,by_]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨NativeCyclicMachine.word_injective _ _ _ xf yf,fun h=>h ▸ rfl⟩

end Paper7.NativeWordEquality
#print axioms Paper7.NativeWordEquality.compared
