import Paper7.NativeDfsOriginWord

namespace Paper7.NativeDfsOrigin.WordRows
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem update_bits (n w src scale dst d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (x c z:ℕ) (small:x<2^n.eval v) (width:n.eval v≤w.eval v)
    (source:src.eval v+n.eval v≤d.eval v) (coef:scale.eval v+w.eval v≤d.eval v) (old:dst.eval v+w.eval v≤d.eval v)
    (raw:view m (src.eval v) (n.eval v)=BitStream.low (n.eval v) x [])
    (factor:view m (scale.eval v) (w.eval v)=BitStream.low (w.eval v) c [])
    (sum_:view m (dst.eval v) (w.eval v)=BitStream.low (w.eval v) z []):
    let out:=rows 0 m ((update n w src scale dst d).rows v)
    (∀i:ℕ,i<d.eval v → (i < dst.eval v ∨ dst.eval v + w.eval v ≤ i) → out i=m i) ∧
      view out (dst.eval v) (w.eval v)=BitStream.low (w.eval v) (c*x+z) []:=by
  have r:=updated n w src scale dst d v m (x:Word (n.eval v)) c z width source coef old
    ((encode_cast _ x).symm ▸ raw) ((encode_cast _ c).symm ▸ factor) ((encode_cast _ z).symm ▸ sum_)
  rw [ZMod.val_natCast_of_lt small,←Nat.cast_mul,←Nat.cast_add,encode_cast] at r
  exact r
end Paper7.NativeDfsOrigin.WordRows
#print axioms Paper7.NativeDfsOrigin.WordRows.update_bits
