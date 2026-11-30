import Paper7.NativeOwnerAddress

/-! Read the chosen one of the two actual printed source symbols. -/
namespace Paper7.NativeOwnerAddress
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem read (width symbols half tile:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (low high:ℕ)
    (first:view m (symbols.eval v) (width.eval v)=(BitStream.low (width.eval v) low []).reverse)
    (last:view m (symbols.eval v+width.eval v) (width.eval v)=(BitStream.low (width.eval v) high []).reverse):
    view m ((ownerAt width symbols half tile).eval v) (width.eval v)=
      (BitStream.low (width.eval v) (if half.eval v≤tile.eval v then high else low) []).reverse:=by
  simp only [ownerAt,Term.plus,Term.times_value,Term.eval,Bin.eval,bit_value]
  split_ifs
  · simpa only [Nat.mul_one] using last
  · simpa only [Nat.mul_zero,Nat.add_zero] using first

#print axioms read
end Paper7.NativeOwnerAddress
